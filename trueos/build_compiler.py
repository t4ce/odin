#!/usr/bin/env python3
"""Build the single-threaded TRUEOS Odin compiler Blueprint."""

from pathlib import Path
import argparse
import os
import shutil
import subprocess


ROOT = Path(__file__).resolve().parent.parent
BUILD = ROOT / 'trueos/build'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--odin', default=os.environ.get('ODIN', 'odin'))
    parser.add_argument('--sdk', type=Path)
    parser.add_argument('--embed-sdk', action='store_true')
    args = parser.parse_args()

    odin = shutil.which(args.odin)
    if not odin:
        parser.error(f'Odin compiler not found: {args.odin}')
    sdk = args.sdk or Path(subprocess.check_output([odin, 'root'], text=True).strip())
    sdk = sdk.resolve()

    subprocess.run(['python3', ROOT / 'trueos/prepare.py', sdk], check=True)
    raw = BUILD / 'odinc.raw.o'
    command = [
        odin, 'build', BUILD / 'src',
        '-target:freestanding_amd64_sysv',
        '-build-mode:obj',
        '-no-thread-local',
        '-disable-red-zone',
        '-reloc-mode:pic',
        '-use-single-module',
        f'-out:{raw}',
    ]
    subprocess.run(command, check=True, env=dict(os.environ, ODIN_ROOT=BUILD / 'sdk'))

    packer = Path(os.environ.get('ODIN_SON_DIR', ROOT.parent / 'odin-son')) / 'trueos/package.py'
    blueprint = BUILD / 'odinc.bp'
    package = ['python3', packer, raw, blueprint]
    if args.embed_sdk:
        # Package the same disposable TRUEOS SDK used to build the compiler,
        # including its freestanding fmt/runtime adapters. Materialize the
        # overlay so the packer can validate every asset without directory
        # symlinks leaving the SDK root.
        package_sdk = BUILD / 'sdk-package'
        if package_sdk.exists():
            shutil.rmtree(package_sdk)
        shutil.copytree(BUILD / 'sdk', package_sdk, symlinks=False)
        package += ['--sdk', package_sdk]
    subprocess.run(package, check=True)


if __name__ == '__main__':
    main()
