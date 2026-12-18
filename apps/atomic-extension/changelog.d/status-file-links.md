### Added

- In `/pdd-status`, click a step's file, or a link in a plan the panel shows, to open it in your default app, in terminals that show links. `PDD_KIT_FILE_LINKS=vscode` opens files in VS Code at their line instead. Atomic opens a clicked link with `xdg-open`, so in WSL it needs an `xdg-open` that passes links to Windows.
  ([#720](https://github.com/githubnext/pdd-kit/pull/720))
