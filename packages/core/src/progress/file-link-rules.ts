/** The decisions behind a /pdd-status file link: whether a link is made, and whether it opens in the default app or in VS Code. */

/** Whether `extension`, lowercase and without its dot, names a type that a default app opens to read on every system. */
export function readableType(extension: string): boolean {
  // A file link never opens a script or a program, which a click could run
  //@ ensures \result ==> (extension !== "" && extension !== "js" && extension !== "mjs" && extension !== "cjs" && extension !== "py" && extension !== "sh" && extension !== "cmd" && extension !== "bat" && extension !== "ps1" && extension !== "vbs" && extension !== "exe")
  //@ ensures \result <==> (extension === "md" || extension === "markdown" || extension === "txt" || extension === "json" || extension === "jsonc" || extension === "yaml" || extension === "yml" || extension === "toml" || extension === "lean" || extension === "tla" || extension === "cfg" || extension === "rs" || extension === "c" || extension === "h" || extension === "cs" || extension === "fst" || extension === "fsti" || extension === "ts" || extension === "tsx" || extension === "mts" || extension === "cts")
  return extension === "md" || extension === "markdown" || extension === "txt" || extension === "json" || extension === "jsonc" || extension === "yaml" || extension === "yml" || extension === "toml" || extension === "lean" || extension === "tla" || extension === "cfg" || extension === "rs" || extension === "c" || extension === "h" || extension === "cs" || extension === "fst" || extension === "fsti" || extension === "ts" || extension === "tsx" || extension === "mts" || extension === "cts";
}

/**
 * How a link to a project path opens: "file" in the default app, "vscode" in VS Code, or "" for no link. `mode` is
 * `PDD_KIT_FILE_LINKS` read as "file", "vscode" or "off"; `remote` says the files are on another machine than the
 * terminal; `inside` that the path stays in the project; `plain` that it holds no control character; `folder` that it
 * names a folder; `readable` that its type is one `readableType` accepts.
 */
export function linkKind(mode: string, remote: boolean, inside: boolean, plain: boolean, folder: boolean, readable: boolean): string {
  // A link opens only a path inside the project with no control character, and none when links are off or the files are elsewhere
  //@ ensures \result !== "" ==> (mode !== "off" && !remote && inside && plain)
  //@ ensures \result === "vscode" <==> (mode === "vscode" && !remote && inside && plain && !folder)
  //@ ensures \result === "file" <==> (mode !== "vscode" && mode !== "off" && !remote && inside && plain && (folder || readable))
  //@ ensures \result === "" || \result === "file" || \result === "vscode"
  if (mode === "off" || remote || !inside || !plain) return "";
  if (mode === "vscode") return folder ? "" : "vscode";
  return folder || readable ? "file" : "";
}
