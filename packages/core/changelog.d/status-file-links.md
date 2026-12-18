### Added

- In the `/pdd-status` panel, each of a step's files and each link to the project in a Markdown file it shows opens on a click, in terminals that show links. A file opens in your default app for its type. Types a click could run, such as `.js`, `.sh` and `.py`, aren't linked. Set `PDD_KIT_FILE_LINKS=vscode` to open every file in VS Code at its line, or `PDD_KIT_FILE_LINKS=off` to turn links off. In WSL, links open from Windows Terminal through `wsl.localhost`. Over SSH, in a Codespace or in a dev container, or when nothing would open a click, paths show as plain text.
  ([#720](https://github.com/githubnext/pdd-kit/pull/720))
