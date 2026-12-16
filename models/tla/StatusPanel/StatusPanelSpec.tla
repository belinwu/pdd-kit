-------------------------- MODULE StatusPanelSpec ---------------------------
EXTENDS Integers, Sequences

Row(t) == IF t = "first" \/ t = "second" THEN "quick" ELSE t
At(ls, k) == {i \in DOMAIN ls : Row(ls[i]) = k}
Point(ls, k) == CHOOSE i \in At(ls, k) : TRUE
Places == {"first", "second", "answer"}
Moves == {"fold", "jump1", "jump2", "jump3", "jump4", "jump5"}
Folds == {"fold"}
Other(v) == IF v = "checklist" THEN "graph" ELSE "checklist"

\* Arrows stop at list ends and reloads keep a surviving key or select the last step that isn't a move back, then the first answer if no step remains.
Selection(p, e, q) ==
    /\ q.rows = (IF e[1] = "load" THEN e[2] ELSE p.rows)
    /\ IF q.rows = <<>> THEN q.selected = ""
       ELSE LET i == Point(q.rows, q.selected)
                old == At(q.rows, p.selected)
            IN /\ At(q.rows, q.selected) # {}
               /\ IF old = {} THEN
                      IF q.rows = <<"answer">> THEN i = 1
                      ELSE q.rows[i] \notin {"answer"} \cup Moves /\ (\A j \in DOMAIN q.rows : j > i => q.rows[j] \in {"answer"} \cup Moves)
                  ELSE IF p.target = "" /\ e[1] \in {"up", "down"} THEN
                      LET j == Point(p.rows, p.selected)
                          next == IF e[1] = "up" THEN j - 1 ELSE j + 1
                      IN i = (IF next \in DOMAIN p.rows THEN next ELSE j)
                  ELSE q.selected = p.selected

\* Enter opens the selected recording even on a reused key, and only that preview's read can change its chat before Escape returns to the list.
Preview(p, e, q) ==
    /\ q.visible.card = q.target
    /\ IF p.target = "" /\ p.selected # "" /\ p.selected \notin Folds /\ e[1] = "enter" THEN
           LET t == p.rows[Point(p.rows, p.selected)]
           IN /\ q.target = t
              /\ IF t \notin Places THEN q.visible.chat = "unreachable"
                 ELSE IF p.cache[t].chat \in {"none", "loading"} THEN
                     q.visible.chat = "loading" /\ q.visible.ticket = Len(p.jobs) + 1
                 ELSE q.visible = p.cache[t]
       ELSE IF e[1] = "esc" THEN q.target = ""
       ELSE /\ q.target = p.target
            /\ IF ~p.closed /\ e[1] \in {"found", "unreachable"} /\ e[2] = p.visible.ticket THEN
                   q.visible.chat = e[1] /\ q.visible.ticket = 0
               ELSE q.visible = p.visible

\* Only p in a linked preview pastes its link on close, and callbacks after disposal leave the display and cache unchanged.
Exit(p, e, q) ==
    LET paste == e[1] = "p" /\ p.target \in Places
    IN /\ q.pasted = (IF paste THEN p.target ELSE p.pasted)
       /\ (q.closed <=> p.closed \/ paste \/ e[1] = "dispose" \/ (e[1] = "esc" /\ p.target = ""))
       /\ (p.closed => <<q.rows, q.selected, q.visible, q.cache, q.view, q.expanded>> = <<p.rows, p.selected, p.visible, p.cache, p.view, p.expanded>>)

Latest(p, t, i) ==
    /\ p.jobs[i].target = t
    /\ \A j \in DOMAIN p.jobs : j > i => p.jobs[j].target # t

\* Only the latest opening that starts a search for a recording can save its result, even while another recording is open.
Cache(p, e, q) ==
    /\ (e[1] = "import" => (q.jobs[e[2]].stage = "root" <=> ~p.closed /\ p.visible.ticket = e[2]))
    /\ \A t \in Places :
        IF ~p.closed /\ e[1] \in {"found", "unreachable"} /\ Latest(p, t, e[2]) THEN
            q.cache[t] = [card |-> t, chat |-> e[1], ticket |-> 0]
        ELSE IF Len(q.jobs) > Len(p.jobs) /\ q.target = t THEN q.cache[t] = q.visible
        ELSE q.cache[t] = p.cache[t]

\* Switching view with g, either way, keeps the same item selected and changes nothing else.
View(p, e, q) ==
    IF e[1] = "g" THEN q = (IF p.target = "" THEN [p EXCEPT !.view = Other(p.view)] ELSE p)
    ELSE q.view = p.view

\* Enter on a +N earlier row opens or folds its earlier moves back, opens no preview and keeps the selection on that row.
Fold(p, e, q) ==
    IF p.target = "" /\ p.selected \in Folds /\ e[1] = "enter" THEN
        /\ q.expanded = (IF p.selected \in p.expanded THEN p.expanded \ {p.selected} ELSE p.expanded \cup {p.selected})
        /\ q.selected = p.selected /\ q.target = "" /\ q.visible = p.visible /\ q.jobs = p.jobs
    ELSE q.expanded = p.expanded
=============================================================================
