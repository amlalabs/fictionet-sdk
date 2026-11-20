import Http1TcpAgreement.Reference

/-!
# The agreement in the house shape

`streamShell`: the TCP connection machine (`TcpSpec.shell`) with the
byte-stream promise in its spec. The steps, room, wake and outlets are
`shell`'s. The invariant adds `Alive` and `Provides`; `GuaranteesUp` adds
`Lives` of what was given. It has `Laws` and `Progress`
(`streamShell_laws`, `streamShell_progress`), and every machine that
refines `shell` refines it under the same relation (`streamShell_refines`,
`streamShell_starts`), so the TCP lane's refinement of the translated `TcpConnection`
carries over with no new proof.

`stacked_legal`: what the agreement means once a machine is stacked on a
TCP connection (`Machines.Spec.stack`, any upper spec, any join). If what
the upper machine guarantees downward is orderly through the join, then in
every state that keeps the pair's invariant the notices the connection has
given up are one legal history. `stacked_taken` is the same read from the
upper machine's side, for the identity join: what it has taken from below,
through `eventOf`, is legal. `stacked_lives` needs no promise from the
upper machine.

These are the row-level forms of the plan's items 3 and 5 for the boundary
between `Tcp` and `Http1Host`: a host that holds `streamShell` rows
keeps `Alive` and `Provides` row by row, and `Http1Host`'s
`GuaranteesDown` (a pair's calls are runs of `callOf`, `orderly_runs`)
gives the hypothesis of `stacked_legal`.
-/

namespace Http1Tcp

open TcpSpec Machines

set_option pp.structureInstances false

/-- The TCP connection machine with the byte-stream promise: `shell`'s
steps, with the agreement in the invariant and `Lives` of the notices
given in `GuaranteesUp`. -/
noncomputable def streamShell (src : IssSource) (start : Shell) :
    Machines.Spec Shell Below Effect Command IpOutput :=
  { shell src engineReserve start with
    Inv := fun s => (shell src engineReserve start).Inv s ∧ Alive s ∧ Provides s
    GuaranteesUp := fun us =>
      (shell src engineReserve start).GuaranteesUp us ∧ Lives (stream us) }

section Laws

variable {src : IssSource} {start : Shell}

theorem streamShell_laws (src : IssSource) (start : Shell) : (streamShell src start).Laws := by
  have L := shell_laws src start
  exact {
    init_trace := fun h => L.init_trace h
    takeBelow := fun h => L.takeBelow h
    takeAbove := fun h => L.takeAbove h
    giveUp := fun h => L.giveUp h
    giveDown := fun h => L.giveDown h
    inv_init := fun h =>
      ⟨L.inv_init h, alive_init (src := src) (start := start) h,
        provides_init (src := src) (start := start) h⟩
    inv_takeBelow := fun i h =>
      ⟨L.inv_takeBelow i.1 h, alive_takeBelow (src := src) (start := start) i.1 h i.2.1,
        provides_takeBelow (src := src) (start := start) i.1 h i.2.2⟩
    inv_takeAbove := fun i h =>
      ⟨L.inv_takeAbove i.1 h, alive_takeAbove (src := src) (start := start) i.1 h i.2.1,
        provides_takeAbove (src := src) (start := start) i.1 h i.2.2⟩
    inv_giveUp := fun i h =>
      ⟨L.inv_giveUp i.1 h,
        alive_giveUp (src := src) (start := start) (k := engineReserve) h i.2.1,
        provides_giveUp (src := src) (start := start) (k := engineReserve) h i.2.2⟩
    inv_giveDown := fun i h =>
      ⟨L.inv_giveDown i.1 h,
        alive_giveDown (src := src) (start := start) (k := engineReserve) h i.2.1,
        provides_giveDown (src := src) (start := start) (k := engineReserve) h i.2.2⟩
    guarantees := fun i =>
      ⟨⟨(L.guarantees i.1).1, Lives.prefix i.2.1.lives⟩, (L.guarantees i.1).2⟩ }

theorem streamShell_progress (src : IssSource) (start : Shell) :
    (streamShell src start).Progress := by
  have P := shell_progress src engineReserve start (by decide)
  have same : ∀ {a a' : Shell}, (shell src engineReserve start).Same a a' →
      (streamShell src start).Same a a' :=
    fun s => ⟨s.roomBelow, s.roomAbove, s.up, s.down, s.wake, s.spent⟩
  exact {
    quietBelow := fun h => ⟨(P.quietBelow h).1, same (P.quietBelow h).2⟩
    quietAbove := fun h => ⟨(P.quietAbove h).1, same (P.quietAbove h).2⟩
    worksBelow := fun i d h => P.worksBelow i.1 d h
    worksAbove := fun i d h => P.worksAbove i.1 d h
    idleBelow := fun i h => P.idleBelow i.1 h
    idleAbove := fun i h => P.idleAbove i.1 h
    blocked := fun i h => P.blocked i.1 h
    live := fun h => P.live h }

/-- It starts where `shell` starts. -/
theorem streamShell_starts {Cfg S : Type} {new : Cfg → Aeneas.Std.Result (Option S)}
    {source : Cfg → IssSource} {first : Cfg → Shell} {R : S → Shell → Prop} {Valid : Cfg → Prop}
    (h : Starts new (fun cfg => shell (source cfg) engineReserve (first cfg)) R Valid) :
    Starts new (fun cfg => streamShell (source cfg) (first cfg)) R Valid :=
  fun cfg => h cfg

end Laws

/-! ## What the agreement means under a stacked machine -/

section Stacked

variable {src : IssSource} {start : Shell}
variable {A₂ X' U W Y' : Type} (Sp₂ : Spec A₂ X' U W Y') (f : Effect → X') (g : Y' → Command)

/-- **Meaning, for any machine above.** Whatever is stacked on the
connection, the notices the connection has given up are a sequence of
legal lives. -/
theorem stacked_lives {a : Shell × A₂}
    (inv : (streamShell src start).stackInv Sp₂ f g a) : Lives (stream a.1.trace.up) :=
  Lives.prefix inv.1.2.1.lives

/-- **Meaning, for an orderly machine above.** If what the upper machine
guarantees downward is orderly through the join, the notices the
connection has given up are one legal history: octets, at most one end,
at most one last event, nothing after it. -/
theorem stacked_legal (L₂ : Sp₂.Laws)
    (orderly : ∀ ds, Sp₂.GuaranteesDown ds → Orderly (ds.map g)) {a : Shell × A₂}
    (inv : (streamShell src start).stackInv Sp₂ f g a) : Legal (stream a.1.trace.up) := by
  obtain ⟨⟨-, -, provides⟩, inv₂, -, above, -, -⟩ := inv
  have down := orderly _ (L₂.guarantees inv₂).2
  have taken : Orderly a.1.trace.above := by
    have eq : a.1.trace.above = (Sp₂.trace a.2).down.map g := above
    rw [eq]
    exact down
  exact Legal.prefix (provides taken).legal

end Stacked

/-- The same from the upper machine's side, for the identity join: what a
machine stacked on a TCP connection has taken from below is, through
`eventOf`, one legal history. -/
theorem stacked_taken {src : IssSource} {start : Shell} {A₂ U W : Type}
    (Sp₂ : Spec A₂ Effect U W Command) (L₂ : Sp₂.Laws)
    (orderly : ∀ ds, Sp₂.GuaranteesDown ds → Orderly ds) {a : Shell × A₂}
    (inv : (streamShell src start).stackInv Sp₂ id id a) :
    Legal (stream (Sp₂.trace a.2).below) := by
  have legal := stacked_legal Sp₂ id id L₂ (fun ds h => by rw [List.map_id]; exact orderly ds h) inv
  have eq : (Sp₂.trace a.2).below = a.1.trace.up.map id := inv.2.2.1
  rw [eq, List.map_id]
  exact legal

#print axioms streamShell_laws
#print axioms streamShell_progress

#print axioms stacked_legal
#print axioms stacked_taken

end Http1Tcp
