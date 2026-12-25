#!/usr/bin/env python3
"""Apply the TRUEOS SDK overlay to an Odin source tree and pack odin-sources.tar.lz4."""

from pathlib import Path
import argparse
import io
import os
import subprocess
import sys
import tarfile
import tempfile
import zipfile


ROOT = Path(__file__).resolve().parent.parent
BUILD = ROOT / 'trueos/build'
COLLECTIONS = ('base', 'core', 'vendor')


def find_sdk_root(root: Path) -> Path:
    if (root / 'base').is_dir() and (root / 'core').is_dir():
        return root
    for candidate in sorted(path for path in root.rglob('*') if path.is_dir()):
        if (candidate / 'base').is_dir() and (candidate / 'core').is_dir():
            return candidate
    raise SystemExit(f'no Odin base/core SDK tree found under {root}')


def extract_source(source: Path, workspace: Path) -> Path:
    if source.is_dir():
        return find_sdk_root(source)
    name = source.name.lower()
    if name.endswith(('.tar.gz', '.tgz', '.tar')):
        with tarfile.open(source, 'r:*') as archive:
            archive.extractall(workspace, filter='data')
    elif name.endswith('.tar.lz4'):
        tar_path = workspace / 'source.tar'
        with tar_path.open('wb') as output:
            subprocess.run(['lz4', '-dc', str(source)], stdout=output, check=True)
        with tarfile.open(tar_path, 'r:') as archive:
            archive.extractall(workspace, filter='data')
    elif name.endswith('.zip'):
        with zipfile.ZipFile(source) as archive:
            archive.extractall(workspace)
    else:
        raise SystemExit(f'unsupported Odin source archive: {source}')
    return find_sdk_root(workspace)


def write_archive(destination: Path) -> None:
    sdk = BUILD / 'sdk'
    entries = []
    for collection in COLLECTIONS:
        root = sdk / collection
        if not root.is_dir():
            if collection in ('base', 'core'):
                raise SystemExit(f'missing collection after overlay: {root}')
            continue
        files = []
        for directory, _, names in os.walk(root, followlinks=True):
            directory = Path(directory)
            for name in names:
                path = directory / name
                if path.is_file() and path.suffix == '.odin':
                    files.append((path.relative_to(sdk).as_posix(), path))
        files.sort(key=lambda item: item[0])
        entries.extend(files)
    destination.parent.mkdir(parents=True, exist_ok=True)
    if destination.name.endswith('.tar.lz4'):
        tar_path = destination.with_suffix('')
    elif destination.name.endswith('.tar'):
        tar_path = destination
    else:
        raise SystemExit('output must end in .tar or .tar.lz4')

    with tarfile.open(tar_path, 'w', format=tarfile.PAX_FORMAT) as archive:
        for name, path in entries:
            data = path.read_bytes()
            info = tarfile.TarInfo(name)
            info.size = len(data)
            info.mode = 0o644
            info.uid = info.gid = info.mtime = 0
            archive.addfile(info, io.BytesIO(data))

    if destination != tar_path:
        subprocess.run(
            ['lz4', '-12', '-BI', '-f', str(tar_path), str(destination)],
            check=True,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
    print(f'{destination}: {destination.stat().st_size} bytes, {len(entries)} entries')


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path, help='Odin source tree or .tar/.tar.gz/.tar.lz4/.zip archive')
    parser.add_argument('output', type=Path, nargs='?', default=BUILD / 'odin-sources.tar.lz4')
    args = parser.parse_args()

    with tempfile.TemporaryDirectory(prefix='odin-sources-') as temporary:
        sdk_root = extract_source(args.source.resolve(), Path(temporary))
        subprocess.run([sys.executable, str(ROOT / 'trueos/prepare.py'), str(sdk_root)], check=True)
        write_archive(args.output.resolve())


if __name__ == '__main__':
    main()
