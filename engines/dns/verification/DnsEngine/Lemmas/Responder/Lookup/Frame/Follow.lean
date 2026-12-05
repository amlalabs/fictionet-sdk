import DnsEngine.Lemmas.Responder.Lookup.Frame.Stage
import DnsEngine.Effect.Responder.Names.NameMax
import DnsEngine.Effect.Responder.Store.FirstAt
import DnsEngine.Effect.Responder.Resolve.AddOnce
import DnsEngine.Effect.Responder.Resolve.Dname
import DnsEngine.Effect.Responder.Resolve.Node
import DnsEngine.Effect.Responder.Resolve.Wildcard
import DnsEngine.Effect.Responder.Resolve.Nxdomain
import DnsEngine.Effect.Responder.Resolve.Closest
import DnsEngine.Effect.Responder.Resolve.Absent
import DnsEngine.Effect.Responder.Resolve.Outside
import DnsEngine.Effect.Responder.Resolve.OneName
import DnsEngine.Effect.Responder.Resolve.Follow

/-! # What each step of the zone lookup keeps

Each function `Server::follow` calls, read through its effect lemma
(`DnsEffect.Responder.Resolve`), keeps what `Moves` names; the name a step
goes on to follow, or hands back as missing, lies inside the stage
(`StepIn`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderLookupFrame
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
variable {M Z R B O S X : Type}

open DnsEffect.Responder.Resolve in
theorem stepIn_doneOr (L : Nat) (r : core.result.Result Unit responder.resolve.Full) :
    StepIn L (doneOr r) := by
  cases r with
  | Ok _ => exact stepIn_done L
  | Err _ => exact stepIn_err L _

/-- The walk of `add_once` adds a zone row to the answer unless it is there. -/
theorem add_once_walk_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {d : Usize}
    {row : responder.RecordRow} (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) {n : Usize}
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply} (w : DnsEffect.Responder.Resolve.AddOnce.Walk MI s rp d row n r s' rp') :
    Moves MI k s rp s' rp' := by
  induction w with
  | present lt read same => exact Moves.refl MI s rp hk
  | next lt read same step rest ih => exact ih
  | added past add => exact (add_moves MI hlaw s rp _ d _ k hk L hL add).1
  | full past add => exact (add_moves MI hlaw s rp _ d _ k hk L hL add).1

theorem add_once_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (d : Usize)
    (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) {r s' rp'}
    (h : responder.resolve.Server.add_once MI s rp d = ok (r, s', rp')) : Moves MI k s rp s' rp' := by
  cases (DnsEffect.Responder.Resolve.add_once_effect MI s rp d r s' rp').mp h with
  | mk read walk => exact add_once_walk_moves MI hlaw k L hk hL walk

open DnsEffect.Responder.Resolve in
/-- The step after a DNAME's CNAME: its target, when it goes on. -/
theorem dnameStep_next {r : core.result.Result Unit responder.resolve.Full} {qtype : U16}
    {nm t a l : Usize} (h : dnameStep r qtype nm t = .Ok (.Next a l)) : a = nm ∧ l = t := by
  unfold dnameStep at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at h
      exact ⟨h.1.symm, h.2.symm⟩

open DnsEffect.Responder.Resolve in
theorem dnameStep_missing {r : core.result.Result Unit responder.resolve.Full} {qtype : U16}
    {nm t a l : Usize} : dnameStep r qtype nm t ≠ .Ok (.Missing a l) := by
  intro h
  unfold dnameStep at h
  split at h
  · cases h
  · split at h <;> cases h

/-- `dname`: the DNAME, the CNAME made from it and the name it leads to,
staged inside the stage; or YXDOMAIN, or `Full`. -/
theorem dname_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (d at_ len : Usize)
    (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) {r s' rp'}
    (h : responder.resolve.Server.dname MI s rp d at_ len = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  cases (DnsEffect.Responder.Resolve.dname_effect MI s rp d at_ len r s' rp').mp h with
  | onceFull once => exact ⟨add_once_moves MI hlaw k L s rp d hk hL once, stepIn_err L _⟩
  | long once shape newLen tooLong =>
    have hm1 := add_once_moves MI hlaw k L s rp d hk hL once
    exact ⟨Moves.of_keeps hm1.keeps hm1.staged hm1.qname_len hm1.echo hm1.qtype hm1.qclass hm1.opt hm1.room,
      stepIn_done L⟩
  | @short s1 s2 rp1 rp2 row pre t res once shape newLen fits tail =>
    have hm1 := add_once_moves MI hlaw k L s rp d hk hL once
    have hL1 := hm1.keeps.stageLen hL hlaw
    cases tail with
    | againFull again =>
      obtain ⟨hm2, -, -⟩ := stage_again_moves MI hlaw s1 rp1 at_ pre k hm1.staged L hL1 again
      exact ⟨hm1.trans hm2, stepIn_err L _⟩
    | dataFull again stage =>
      obtain ⟨hm2, -, -⟩ := stage_again_moves MI hlaw s1 rp1 at_ pre k hm1.staged L hL1 again
      obtain ⟨hm3, -, -⟩ :=
        stage_octets_moves MI hlaw _ _ _ _ k hm2.staged L (hm2.keeps.stageLen hL1 hlaw) stage
      exact ⟨(hm1.trans hm2).trans hm3, stepIn_err L _⟩
    | @pushed nm a3 e de s3 s4 s5 rp3 rp4 rp5 rec r0 again stage nameEnd dataEnd built push =>
      obtain ⟨hm2, ho2, -⟩ := stage_again_moves MI hlaw s1 rp1 at_ pre k hm1.staged L hL1 again
      obtain ⟨hm3, ho3, -⟩ :=
        stage_octets_moves MI hlaw _ _ _ _ k hm2.staged L (hm2.keeps.stageLen hL1 hlaw) stage
      have hm4 := push_moves MI hlaw _ _ _ _ k hm3.staged push
      obtain ⟨e2, e2s, e2L⟩ := ho2 nm rfl
      obtain ⟨e3, e3s, e3L⟩ := ho3 a3 rfl
      have hnm : nm.val + t.val ≤ L ∧ t.val ≤ 65535 := by
        rw [DnsEffect.Responder.Names.NAME_MAX_val] at fits
        rw [e3] at e3L
        constructor <;> omega
      refine ⟨((hm1.trans hm2).trans hm3).trans hm4, fun a l hal => ?_⟩
      rcases hal with hal | hal
      · obtain ⟨rfl, rfl⟩ := dnameStep_next hal
        exact hnm
      · exact absurd hal dnameStep_missing

/-- Where `node` puts a zone row: `add` or `add_once`. -/
theorem node_put_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {i : Usize} {fresh : Bool}
    {r : core.result.Result Unit responder.resolve.Full} {s1 : responder.Server M Z R B O S X}
    {rp1 : responder.write.Reply} (hk : k ≤ rp.staged.val) (hL : StageLen MI s L)
    (put : DnsEffect.Responder.Resolve.Node.Put MI s rp i fresh r s1 rp1) : Moves MI k s rp s1 rp1 := by
  cases put with
  | add isFresh add => exact (add_moves MI hlaw s rp _ i _ k hk L hL add).1
  | addFull isFresh add => exact (add_moves MI hlaw s rp _ i _ k hk L hL add).1
  | once notFresh once => exact add_once_moves MI hlaw k L s rp i hk hL once

/-- The walk of `node` over the zone rows. -/
theorem node_walk_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) {z at_ : Usize} {qtype : U16} {fresh : Bool} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {added : I32} {i : Usize}
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.Node.Walk MI z at_ qtype fresh s rp added i r s' rp') :
    k ≤ rp.staged.val → StageLen MI s L → Moves MI k s rp s' rp' ∧ StepIn L r := by
  induction w with
  | pass cell step rest ih => exact ih
  | put cell put count step rest ih =>
    intro hk hL
    have hm1 := node_put_moves MI hlaw k L hk hL put
    obtain ⟨hm2, hs2⟩ := ih hm1.staged (hm1.keeps.stageLen hL hlaw)
    exact ⟨hm1.trans hm2, hs2⟩
  | full cell put => intro hk hL; exact ⟨node_put_moves MI hlaw k L hk hL put, stepIn_err L _⟩
  | nodata past neg => intro hk hL; exact ⟨negative_moves MI hlaw _ _ z _ k hk L hL neg, stepIn_doneOr L _⟩
  | answered past some addl =>
    intro hk hL; exact ⟨additional_moves MI hlaw k L _ _ hk hL addl, stepIn_doneOr L _⟩

/-- What zone row `i` is, as the wildcard walk reads it. -/
theorem wild_at_read {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {z star : Usize} {qtype : U16} {cname : Bool} {i : Usize} {row : responder.RecordRow} {b : Bool}
    (cell : DnsEffect.Responder.Resolve.Wildcard.At MI s z star qtype cname i row b) :
    i.val < s.records_len.val ∧ responder.store.Server.record MI s i = ok row := by
  cases cell with
  | untaken lt read selects untaken => exact ⟨lt, read⟩
  | taken lt read selects taken octets view owner => exact ⟨lt, read⟩

/-- The walk of `wildcard`: the rows of the wildcard with the name as owner;
the CNAME's target it goes on to follow lies inside the stage. -/
theorem wildcard_walk_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) {z at_ len star : Usize} {qtype : U16} {cname : Bool} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {next : Option (Usize × Usize)} {added : I32} {i : Usize}
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.Wildcard.Walk MI z at_ len star qtype cname s rp next added i r s' rp') :
    k ≤ rp.staged.val → StageLen MI s L → RowsShort MI s →
      (∀ a l, next = some (a, l) → a.val + l.val ≤ L ∧ l.val ≤ 65535) →
      Moves MI k s rp s' rp' ∧ StepIn L r := by
  induction w with
  | pass cell step rest ih => exact ih
  | @added s s1 s2 rp rp1 rp2 next added added1 i i1 d row res cell add count step rest ih =>
    intro hk hL hrd hnx
    obtain ⟨hil, hrow⟩ := wild_at_read cell
    obtain ⟨hm1, hb1⟩ := add_moves MI hlaw s rp _ i _ k hk L hL add
    have hnx1 : ∀ a l, DnsEffect.Responder.Resolve.nextOf row qtype d next = some (a, l) →
        a.val + l.val ≤ L ∧ l.val ≤ 65535 := by
      intro a l ha
      unfold DnsEffect.Responder.Resolve.nextOf at ha
      split at ha
      · simp only [Option.some.injEq, Prod.mk.injEq] at ha
        obtain ⟨rfl, rfl⟩ := ha
        exact ⟨hb1 row hrow d rfl, hrd i row hil hrow⟩
      · exact hnx a l ha
    obtain ⟨hm2, hs2⟩ := ih hm1.staged (hm1.keeps.stageLen hL hlaw) (hm1.keeps.rowsShort hrd) hnx1
    exact ⟨hm1.trans hm2, hs2⟩
  | full cell add => intro hk hL _ _; exact ⟨(add_moves MI hlaw _ _ _ _ _ k hk L hL add).1, stepIn_err L _⟩
  | follow past =>
    intro hk hL _ hnx
    refine ⟨Moves.refl MI _ _ hk, fun a l hal => ?_⟩
    rcases hal with hal | hal
    · simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
      obtain ⟨rfl, rfl⟩ := hal
      exact hnx _ _ rfl
    · cases hal
  | nodata past neg =>
    intro hk hL _ _; exact ⟨negative_moves MI hlaw _ _ z _ k hk L hL neg, stepIn_doneOr L _⟩
  | answered past some addl =>
    intro hk hL _ _; exact ⟨additional_moves MI hlaw k L _ _ hk hL addl, stepIn_doneOr L _⟩

/-- `nxdomain`: NXDOMAIN with the SOA, or the name handed back as missing. -/
theorem nxdomain_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z at_ len : Usize)
    (ask : responder.Ask) (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) (hin : at_.val + len.val ≤ L ∧ len.val ≤ 65535)
    {r s' rp'} (h : responder.resolve.Server.nxdomain MI s rp z at_ len ask = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  cases (DnsEffect.Responder.Resolve.nxdomain_effect MI s rp z at_ len ask r s' rp').mp h with
  | blocked view isBlocked neg =>
    have hm1 := negative_moves MI hlaw s { rp with blocked := true } z _ k hk L hL neg
    exact ⟨Moves.of_keeps hm1.keeps hm1.staged hm1.qname_len hm1.echo hm1.qtype hm1.qclass hm1.opt hm1.room,
      stepIn_doneOr L _⟩
  | missing view notBlocked asks =>
    refine ⟨Moves.refl MI s rp hk, fun a l hal => ?_⟩
    rcases hal with hal | hal
    · cases hal
    · simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Missing.injEq] at hal
      obtain ⟨rfl, rfl⟩ := hal
      exact hin
  | negative view notBlocked never neg =>
    exact ⟨negative_moves MI hlaw s rp z _ k hk L hL neg, stepIn_doneOr L _⟩

/-- `wildcard`: the rows of the wildcard with the name as owner. -/
theorem wildcard_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z at_ len star : Usize)
    (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) (hrd : RowsShort MI s) {r s' rp'}
    (h : responder.resolve.Server.wildcard MI s rp z at_ len star = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  cases (DnsEffect.Responder.Resolve.wildcard_effect MI s rp z at_ len star r s' rp').mp h with
  | mk beside walk => exact wildcard_walk_moves MI hlaw k L walk hk hL hrd (fun _ _ h => by cases h)

/-- `closest`: the wildcard at the closest encloser, or NXDOMAIN. -/
theorem closest_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z : Usize)
    (nm : Usize × Usize) (ancestor : Usize) (ask : responder.Ask) (hk : k ≤ rp.staged.val)
    (hL : StageLen MI s L) (hrd : RowsShort MI s) (hin : nm.1.val + nm.2.val ≤ L ∧ nm.2.val ≤ 65535)
    {r s' rp'} (h : responder.resolve.Server.closest MI s rp z nm ancestor ask = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  obtain ⟨at_, len⟩ := nm
  have stagedMoves : ∀ {b : Bool} {s2 : responder.Server M Z R B O S X} {rp2 : responder.write.Reply},
      DnsEffect.Responder.Resolve.Closest.Staged MI s rp ancestor b s2 rp2 → Moves MI k s rp s2 rp2 := by
    intro b s2 rp2 st
    cases st with
    | starFull view nameEnd rest_ stage => exact (stage_len_moves MI hlaw s rp _ _ _ k hk L hL stage).1
    | ancestorFull view nameEnd rest_ stage again =>
      have hm1 := (stage_len_moves MI hlaw s rp _ _ _ k hk L hL stage).1
      exact hm1.trans (stage_again_moves MI hlaw _ _ _ _ k hm1.staged L (hm1.keeps.stageLen hL hlaw) again).1
    | staged view nameEnd rest_ stage again =>
      have hm1 := (stage_len_moves MI hlaw s rp _ _ _ k hk L hL stage).1
      exact hm1.trans (stage_again_moves MI hlaw _ _ _ _ k hm1.staged L (hm1.keeps.stageLen hL hlaw) again).1
  cases (DnsEffect.Responder.Resolve.closest_effect MI s rp z at_ len ancestor ask r s' rp').mp h with
  | full staged => exact ⟨stagedMoves staged, stepIn_err L _⟩
  | wildcard staged view held wild =>
    have hm2 := stagedMoves staged
    obtain ⟨hm3, hs3⟩ := wildcard_moves MI hlaw k L _ _ z at_ len _ hm2.staged (hm2.keeps.stageLen hL hlaw)
      (hm2.keeps.rowsShort hrd) wild
    exact ⟨hm2.trans hm3, hs3⟩
  | @nxdomain s2 s3 rp2 rp3 st2 res staged view notHeld nx =>
    have hm2 := stagedMoves staged
    have hm2' : Moves MI k s rp s2 { rp2 with staged := rp.staged } :=
      Moves.of_keeps hm2.keeps hk hm2.qname_len hm2.echo hm2.qtype hm2.qclass hm2.opt hm2.room
    obtain ⟨hm3, hs3⟩ := nxdomain_moves MI hlaw k L s2 { rp2 with staged := rp.staged } z at_ len ask hk
      (hm2.keeps.stageLen hL hlaw) hin nx
    exact ⟨hm2'.trans hm3, hs3⟩

/-- The walk of `absent` up the name's ancestors: the closest encloser's
wildcard, or NXDOMAIN. -/
theorem absent_walk_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {z at_ len : Usize}
    {ask : responder.Ask} {st : Slice U8} {labels j : Usize} (hk : k ≤ rp.staged.val)
    (hL : StageLen MI s L) (hrd : RowsShort MI s) (hin : at_.val + len.val ≤ L ∧ len.val ≤ 65535)
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.Absent.Walk MI s rp z at_ len ask st labels j r s' rp') :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  induction w with
  | up le skip notHeld step rest ih => exact ih
  | closest le skip held found => exact closest_moves MI hlaw k L s rp z (at_, len) _ ask hk hL hrd hin found
  | none past nx => exact nxdomain_moves MI hlaw k L s rp z at_ len ask hk hL hin nx

theorem absent_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z at_ len : Usize)
    (ask : responder.Ask) (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) (hrd : RowsShort MI s)
    (hin : at_.val + len.val ≤ L ∧ len.val ≤ 65535)
    {r s' rp'} (h : responder.resolve.Server.absent MI s rp z at_ len ask = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  cases (DnsEffect.Responder.Resolve.absent_effect MI s rp z at_ len ask r s' rp').mp h with
  | mk view count walk => exact absent_walk_moves MI hlaw k L hk hL hrd hin walk

/-- The row `first_at` finds is a zone row. -/
theorem first_at_lt (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z : Usize)
    (x : Slice U8) (a : Usize) (kind : Option U16) {c : Usize}
    (h : responder.store.Server.first_at MI s z x a kind = ok (some c)) : c.val < s.records_len.val := by
  rcases DnsEffect.Responder.Store.Scan.first
      ((DnsEffect.Responder.Store.first_at_effect MI s z x a kind (some c)).mp h) with
    ⟨k, _hk⟩ | ⟨hv, -⟩
  · obtain ⟨-, hlt, -, hhit⟩ := _hk
    obtain ⟨hv, -⟩ := hhit
    cases hv
    exact hlt
  · cases hv

/-- `node`: the name's CNAME, whose target lies inside the stage; or the
rows the QTYPE selects, or NODATA. -/
theorem node_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z at_ len : Usize)
    (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) (hrd : RowsShort MI s)
    {r s' rp'} (h : responder.resolve.Server.node MI s rp z at_ len = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  cases (DnsEffect.Responder.Resolve.node_effect MI s rp z at_ len r s' rp').mp h with
  | @cname b st c d s1 rp1 row beside wanted view first add read =>
    have hcl : c.val < s.records_len.val := first_at_lt MI s z _ _ _ first
    obtain ⟨hm1, hb1⟩ := add_moves MI hlaw s rp _ c _ k hk L hL add
    rw [hm1.keeps.record] at read
    refine ⟨hm1, fun a l hal => ?_⟩
    rcases hal with hal | hal
    · simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
      obtain ⟨rfl, rfl⟩ := hal
      exact ⟨hb1 row read d rfl, hrd c row hcl read⟩
    · cases hal
  | cnameFull beside wanted view first add => exact ⟨(add_moves MI hlaw s rp _ _ _ k hk L hL add).1, stepIn_err L _⟩
  | noCname beside wanted view first walk => exact node_walk_moves MI hlaw k L walk hk hL
  | data beside notWanted walk => exact node_walk_moves MI hlaw k L walk hk hL

theorem moves_aa {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    {rp rp' : responder.write.Reply} {b : Bool} (h : Moves MI k s { rp with aa := b } s' rp') :
    Moves MI k s rp s' rp' :=
  Moves.of_keeps h.keeps h.staged h.qname_len h.echo h.qtype h.qclass h.opt h.room

/-- One name of the answer: what `one_name` keeps, and the name it goes on
to follow or hands back lies inside the stage. -/
theorem one_name_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (at_ len : Usize)
    (first : Bool) (ask : responder.Ask) (hk : k ≤ rp.staged.val) (hL : StageLen MI s L)
    (hrd : RowsShort MI s) (hin : at_.val + len.val ≤ L ∧ len.val ≤ 65535)
    {r s' rp'} (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  cases (DnsEffect.Responder.Resolve.one_name_effect MI s rp at_ len first ask r s' rp').mp h with
  | loop followed isLoop =>
    exact ⟨Moves.of_keeps (Keeps.refl MI k s) hk rfl rfl rfl rfl rfl id, stepIn_done L⟩
  | outsideFirst look isFirst outside =>
    obtain ⟨rfl, run⟩ := (DnsEffect.Responder.Resolve.outside_effect MI s _ rp _ at_).mp outside
    cases run <;> exact ⟨Moves.of_keeps (Keeps.refl MI k _) hk rfl rfl rfl rfl rfl id, stepIn_done L⟩
  | outsideLater look notFirst => exact ⟨Moves.refl MI s rp hk, stepIn_done L⟩
  | node zoned exists_ node =>
    have := node_moves MI hlaw k L s { rp with aa := DnsEffect.Responder.Resolve.aaOf first rp } _ at_ len hk hL hrd node
    exact ⟨moves_aa this.1, this.2⟩
  | nodata zoned noData held neg =>
    exact ⟨moves_aa (negative_moves MI hlaw s { rp with aa := DnsEffect.Responder.Resolve.aaOf first rp } _ _ k hk L hL neg), stepIn_doneOr L _⟩
  | absent zoned noData notHeld noDname absent =>
    have := absent_moves MI hlaw k L s { rp with aa := DnsEffect.Responder.Resolve.aaOf first rp } _ at_ len ask hk hL hrd hin absent
    exact ⟨moves_aa this.1, this.2⟩
  | dname zoned noData notHeld above dname =>
    have := dname_moves MI hlaw k L s { rp with aa := DnsEffect.Responder.Resolve.aaOf first rp } _ at_ len hk hL dname
    exact ⟨moves_aa this.1, this.2⟩
  | dsAtCut zoned atCut isDs node =>
    have := node_moves MI hlaw k L s { rp with aa := DnsEffect.Responder.Resolve.aaOf first rp } _ at_ len hk hL hrd node
    exact ⟨moves_aa this.1, this.2⟩
  | referral zoned atCut notDs ref =>
    exact ⟨referral_moves MI hlaw k L s rp _ _ hk hL ref, stepIn_doneOr L _⟩

/-- The walk of `follow` over its turns. -/
theorem follow_walk_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) {ask : responder.Ask} {turns : Usize} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {at_ len : Usize} {first : Bool} {turn : Usize}
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.Follow.Walk MI ask turns s rp at_ len first turn r s' rp') :
    k ≤ rp.staged.val → StageLen MI s L → RowsShort MI s → at_.val + len.val ≤ L ∧ len.val ≤ 65535 →
      Moves MI k s rp s' rp' ∧ StepIn L r ∧ ∀ a l, r ≠ .Ok (.Next a l) := by
  induction w with
  | next lt one step rest ih =>
    intro hk hL hrd hin
    obtain ⟨hm1, hs1⟩ := one_name_moves MI hlaw k L _ _ _ _ _ ask hk hL hrd hin one
    obtain ⟨hm2, hs2, hn2⟩ := ih hm1.staged (hm1.keeps.stageLen hL hlaw) (hm1.keeps.rowsShort hrd)
      (hs1 _ _ (Or.inl rfl))
    exact ⟨hm1.trans hm2, hs2, hn2⟩
  | done lt one =>
    intro hk hL hrd hin
    exact ⟨(one_name_moves MI hlaw k L _ _ _ _ _ ask hk hL hrd hin one).1, stepIn_done L,
      fun _ _ h => by cases h⟩
  | missing lt one =>
    intro hk hL hrd hin
    obtain ⟨hm1, hs1⟩ := one_name_moves MI hlaw k L _ _ _ _ _ ask hk hL hrd hin one
    exact ⟨hm1, hs1, fun _ _ h => by cases h⟩
  | full lt one =>
    intro hk hL hrd hin
    exact ⟨(one_name_moves MI hlaw k L _ _ _ _ _ ask hk hL hrd hin one).1, stepIn_err L _,
      fun _ _ h => by cases h⟩
  | out past =>
    intro hk _ _ _
    exact ⟨Moves.refl MI _ _ hk, stepIn_err L _, fun _ _ h => by cases h⟩

/-- `Server::follow`, the zone lookup, keeps the server but the stage and
sections arenas (their lengths and the stage's first `k` octets too, for any
`k` up to the octets staged), keeps the reply's question and OPT and stages
at least `k` octets; a name it hands back as missing lies inside the
stage. -/
theorem follow_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (ask : responder.Ask)
    (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) (hrd : RowsShort MI s)
    (hin : rp.qname_len.val ≤ L ∧ rp.qname_len.val ≤ 65535)
    {r s' rp'} (h : responder.resolve.Server.follow MI s rp ask = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r ∧ ∀ a l, r ≠ .Ok (.Next a l) := by
  cases (DnsEffect.Responder.Resolve.follow_effect MI s rp ask r s' rp').mp h with
  | mk view turns_ walk => exact follow_walk_moves MI hlaw k L walk hk hL hrd (by simpa using hin)

end DnsResponderLookupFrame
