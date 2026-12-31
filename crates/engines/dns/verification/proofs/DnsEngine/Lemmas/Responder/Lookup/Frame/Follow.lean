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
  match w with
  | .present .. => exact Moves.refl MI s rp hk
  | .next (rest := rest) .. => exact add_once_walk_moves MI hlaw k L hk hL rest
  | .added (add := add) .. => exact (add_moves MI hlaw s rp _ d _ k hk L hL add).1
  | .full (add := add) .. => exact (add_moves MI hlaw s rp _ d _ k hk L hL add).1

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
  have run := (DnsEffect.Responder.Resolve.dname_effect MI s rp d at_ len r s' rp').mp h
  match run with
  | .onceFull (once := once) => exact ⟨add_once_moves MI hlaw k L s rp d hk hL once, stepIn_err L _⟩
  | .long (once := once) .. => exact ⟨(add_once_moves MI hlaw k L s rp d hk hL once).to, stepIn_done L⟩
  | .short (s1 := s1) (reply1 := rp1) (pre := pre) (t := t) (once := once) (fits := fits) (tail := tail) .. =>
    have hm1 := add_once_moves MI hlaw k L s rp d hk hL once
    have hL1 := hm1.keeps.stageLen hL hlaw
    match tail with
    | .againFull (again := again) =>
      obtain ⟨hm2, -, -⟩ := stage_again_moves MI hlaw s1 rp1 at_ pre k hm1.staged L hL1 again
      exact ⟨hm1.trans hm2, stepIn_err L _⟩
    | .dataFull (again := again) (stage := stage) =>
      obtain ⟨hm2, -, -⟩ := stage_again_moves MI hlaw s1 rp1 at_ pre k hm1.staged L hL1 again
      obtain ⟨hm3, -, -⟩ :=
        stage_octets_moves MI hlaw _ _ _ _ k hm2.staged L (hm2.keeps.stageLen hL1 hlaw) stage
      exact ⟨(hm1.trans hm2).trans hm3, stepIn_err L _⟩
    | .pushed (nm := nm) (a3 := a3) (again := again) (stage := stage) (push := push) .. =>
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
  match put with
  | .add (add := add) .. => exact (add_moves MI hlaw s rp _ i _ k hk L hL add).1
  | .addFull (add := add) .. => exact (add_moves MI hlaw s rp _ i _ k hk L hL add).1
  | .once (once := once) .. => exact add_once_moves MI hlaw k L s rp i hk hL once

/-- The walk of `node` over the zone rows. -/
theorem node_walk_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) {z at_ : Usize} {qtype : U16} {fresh : Bool} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {added : I32} {i : Usize}
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.Node.Walk MI z at_ qtype fresh s rp added i r s' rp') :
    k ≤ rp.staged.val → StageLen MI s L → Moves MI k s rp s' rp' ∧ StepIn L r := by
  match w with
  | .pass (rest := rest) .. => exact node_walk_moves MI hlaw k L rest
  | .put (put := put) (rest := rest) .. =>
    intro hk hL
    have hm1 := node_put_moves MI hlaw k L hk hL put
    obtain ⟨hm2, hs2⟩ := node_walk_moves MI hlaw k L rest hm1.staged (hm1.keeps.stageLen hL hlaw)
    exact ⟨hm1.trans hm2, hs2⟩
  | .full (put := put) .. => intro hk hL; exact ⟨node_put_moves MI hlaw k L hk hL put, stepIn_err L _⟩
  | .nodata (neg := neg) .. =>
    intro hk hL; exact ⟨negative_moves MI hlaw _ _ z _ k hk L hL neg, stepIn_doneOr L _⟩
  | .answered (addl := addl) .. =>
    intro hk hL; exact ⟨additional_moves MI hlaw k L _ _ hk hL addl, stepIn_doneOr L _⟩

/-- What zone row `i` is, as the wildcard walk reads it. -/
theorem wild_at_read {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {z star : Usize} {qtype : U16} {cname : Bool} {i : Usize} {row : responder.RecordRow} {b : Bool}
    (cell : DnsEffect.Responder.Resolve.Wildcard.At MI s z star qtype cname i row b) :
    i.val < s.records_len.val ∧ responder.store.Server.record MI s i = ok row := by
  match cell with
  | .untaken (lt := lt) (read := read) .. => exact ⟨lt, read⟩
  | .taken (lt := lt) (read := read) .. => exact ⟨lt, read⟩

/-- The walk of `wildcard`: the rows of the wildcard with the name as owner;
the CNAME's target it goes on to follow lies inside the stage. -/
theorem wildcard_walk_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) {z at_ len star : Usize} {qtype wanted : U16} {cname : Bool}
    {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {next : Option (Usize × Usize)} {added : I32} {i : Usize}
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.Wildcard.Walk MI z at_ len star qtype wanted cname s rp next added i r s' rp') :
    k ≤ rp.staged.val → StageLen MI s L → RowsShort MI s →
      (∀ a l, next = some (a, l) → a.val + l.val ≤ L ∧ l.val ≤ 65535) →
      Moves MI k s rp s' rp' ∧ StepIn L r := by
  match w with
  | .pass (rest := rest) .. => exact wildcard_walk_moves MI hlaw k L rest
  | .added (s := s) (reply := rp) (next := next) (i := i) (d := d) (row := row) (cell := cell) (add := add)
      (rest := rest) .. =>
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
    obtain ⟨hm2, hs2⟩ := wildcard_walk_moves MI hlaw k L rest hm1.staged (hm1.keeps.stageLen hL hlaw)
      (hm1.keeps.rowsShort hrd) hnx1
    exact ⟨hm1.trans hm2, hs2⟩
  | .full (add := add) .. =>
    intro hk hL _ _; exact ⟨(add_moves MI hlaw _ _ _ _ _ k hk L hL add).1, stepIn_err L _⟩
  | .follow .. =>
    intro hk hL _ hnx
    refine ⟨Moves.refl MI _ _ hk, fun a l hal => ?_⟩
    rcases hal with hal | hal
    · simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
      obtain ⟨rfl, rfl⟩ := hal
      exact hnx _ _ rfl
    · cases hal
  | .nodata (neg := neg) .. =>
    intro hk hL _ _; exact ⟨negative_moves MI hlaw _ _ z _ k hk L hL neg, stepIn_doneOr L _⟩
  | .answered (addl := addl) .. =>
    intro hk hL _ _; exact ⟨additional_moves MI hlaw k L _ _ hk hL addl, stepIn_doneOr L _⟩

/-- `nxdomain`: NXDOMAIN with the SOA, or the name handed back as missing. -/
theorem nxdomain_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z at_ len : Usize)
    (ask : responder.Ask) (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) (hin : at_.val + len.val ≤ L ∧ len.val ≤ 65535)
    {r s' rp'} (h : responder.resolve.Server.nxdomain MI s rp z at_ len ask = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  cases (DnsEffect.Responder.Resolve.nxdomain_effect MI s rp z at_ len ask r s' rp').mp h with
  | blocked view isBlocked neg =>
    exact ⟨(negative_moves MI hlaw s { rp with blocked := true } z _ k hk L hL neg).from, stepIn_doneOr L _⟩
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
  match (DnsEffect.Responder.Resolve.wildcard_effect MI s rp z at_ len star r s' rp').mp h with
  | .mk (walk := walk) .. => exact wildcard_walk_moves MI hlaw k L walk hk hL hrd (fun _ _ h => by cases h)
  | .unheld .. => exact ⟨.refl MI _ _ hk, stepIn_err L _⟩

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
    match st with
    | .starFull (stage := stage) .. => exact (stage_len_moves MI hlaw s rp _ _ _ k hk L hL stage).1
    | .ancestorFull (stage := stage) (again := again) .. =>
      have hm1 := (stage_len_moves MI hlaw s rp _ _ _ k hk L hL stage).1
      exact hm1.trans (stage_again_moves MI hlaw _ _ _ _ k hm1.staged L (hm1.keeps.stageLen hL hlaw) again).1
    | .staged (stage := stage) (again := again) .. =>
      have hm1 := (stage_len_moves MI hlaw s rp _ _ _ k hk L hL stage).1
      exact hm1.trans (stage_again_moves MI hlaw _ _ _ _ k hm1.staged L (hm1.keeps.stageLen hL hlaw) again).1
  have run := (DnsEffect.Responder.Resolve.closest_effect MI s rp z at_ len ancestor ask r s' rp').mp h
  match run with
  | .full (staged := staged) => exact ⟨stagedMoves staged, stepIn_err L _⟩
  | .wildcard (staged := staged) (wild := wild) .. =>
    have hm2 := stagedMoves staged
    obtain ⟨hm3, hs3⟩ := wildcard_moves MI hlaw k L _ _ z at_ len _ hm2.staged (hm2.keeps.stageLen hL hlaw)
      (hm2.keeps.rowsShort hrd) wild
    exact ⟨hm2.trans hm3, hs3⟩
  | .nxdomain (s2 := s2) (reply2 := rp2) (staged := staged) (nx := nx) .. =>
    have hm2 := stagedMoves staged
    have hm2' : Moves MI k s rp s2 { rp2 with staged := rp.staged } := hm2.to (fun _ => hk)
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
  match w with
  | .up (rest := rest) .. => exact absent_walk_moves MI hlaw k L hk hL hrd hin rest
  | .closest (found := found) .. => exact closest_moves MI hlaw k L s rp z (at_, len) _ ask hk hL hrd hin found
  | .none (nx := nx) .. => exact nxdomain_moves MI hlaw k L s rp z at_ len ask hk hL hin nx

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
    (h : responder.store.Server.first_at MI s z x a kind = ok (some c)) : c.val < s.records_len.val :=
  (DnsEffect.Responder.Store.Scan.some_hit
    ((DnsEffect.Responder.Store.first_at_effect MI s z x a kind (some c)).mp h) rfl).1

/-- `node`: the name's CNAME, whose target lies inside the stage; or the
rows the QTYPE selects, or NODATA. -/
theorem node_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z at_ len : Usize)
    (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) (hrd : RowsShort MI s)
    {r s' rp'} (h : responder.resolve.Server.node MI s rp z at_ len = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  have run := (DnsEffect.Responder.Resolve.node_effect MI s rp z at_ len r s' rp').mp h
  match run with
  | .cname (c := c) (d := d) (row := row) (first := first) (add := add) (read := read) .. =>
    have hcl : c.val < s.records_len.val := first_at_lt MI s z _ _ _ first
    obtain ⟨hm1, hb1⟩ := add_moves MI hlaw s rp _ c _ k hk L hL add
    rw [hm1.keeps.record] at read
    refine ⟨hm1, fun a l hal => ?_⟩
    rcases hal with hal | hal
    · simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
      obtain ⟨rfl, rfl⟩ := hal
      exact ⟨hb1 row read d rfl, hrd c row hcl read⟩
    · cases hal
  | .cnameFull (add := add) .. => exact ⟨(add_moves MI hlaw s rp _ _ _ k hk L hL add).1, stepIn_err L _⟩
  | .unheld .. => exact ⟨.refl MI _ _ hk, stepIn_err L _⟩
  | .noCname (walk := walk) .. => exact node_walk_moves MI hlaw k L walk hk hL
  | .data (walk := walk) .. => exact node_walk_moves MI hlaw k L walk hk hL

/-- One name of the answer: what `one_name` keeps, and the name it goes on
to follow or hands back lies inside the stage. -/
theorem one_name_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (at_ len : Usize)
    (first : Bool) (ask : responder.Ask) (hk : k ≤ rp.staged.val) (hL : StageLen MI s L)
    (hrd : RowsShort MI s) (hin : at_.val + len.val ≤ L ∧ len.val ≤ 65535)
    {r s' rp'} (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  have run := (DnsEffect.Responder.Resolve.one_name_effect MI s rp at_ len first ask r s' rp').mp h
  match run with
  | .loop .. => exact ⟨(Moves.refl MI s rp hk).to, stepIn_done L⟩
  | .outsideFirst (outside := outside) .. =>
    obtain ⟨rfl, run⟩ := (DnsEffect.Responder.Resolve.outside_effect MI s _ rp _ at_).mp outside
    cases run <;> exact ⟨(Moves.refl MI _ rp hk).to, stepIn_done L⟩
  | .outsideLater .. => exact ⟨Moves.refl MI s rp hk, stepIn_done L⟩
  | .node (node := node) .. =>
    have := node_moves MI hlaw k L s { rp with aa := DnsEffect.Responder.Resolve.aaOf first rp } _ at_ len hk hL hrd node
    exact ⟨this.1.from, this.2⟩
  | .nodata (neg := neg) .. =>
    exact ⟨(negative_moves MI hlaw s { rp with aa := DnsEffect.Responder.Resolve.aaOf first rp } _ _ k hk L hL neg).from,
      stepIn_doneOr L _⟩
  | .absent (absent := absent) .. =>
    have := absent_moves MI hlaw k L s { rp with aa := DnsEffect.Responder.Resolve.aaOf first rp } _ at_ len ask hk hL hrd hin absent
    exact ⟨this.1.from, this.2⟩
  | .dname (dname := dname) .. =>
    have := dname_moves MI hlaw k L s { rp with aa := DnsEffect.Responder.Resolve.aaOf first rp } _ at_ len hk hL dname
    exact ⟨this.1.from, this.2⟩
  | .dsAtCut (node := node) .. =>
    have := node_moves MI hlaw k L s { rp with aa := DnsEffect.Responder.Resolve.aaOf first rp } _ at_ len hk hL hrd node
    exact ⟨this.1.from, this.2⟩
  | .referral (ref := ref) .. =>
    exact ⟨referral_moves MI hlaw k L s rp _ _ hk hL ref, stepIn_doneOr L _⟩
  | .triedCut .. => exact ⟨.refl MI s rp hk, stepIn_err L _⟩

/-- The walk of `follow` over its turns. -/
theorem follow_walk_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) {ask : responder.Ask} {turns : Usize} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {at_ len : Usize} {first : Bool} {turn : Usize}
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.Follow.Walk MI ask turns s rp at_ len first turn r s' rp') :
    k ≤ rp.staged.val → StageLen MI s L → RowsShort MI s → at_.val + len.val ≤ L ∧ len.val ≤ 65535 →
      Moves MI k s rp s' rp' ∧ StepIn L r ∧ ∀ a l, r ≠ .Ok (.Next a l) := by
  match w with
  | .next (one := one) (rest := rest) .. =>
    intro hk hL hrd hin
    obtain ⟨hm1, hs1⟩ := one_name_moves MI hlaw k L _ _ _ _ _ ask hk hL hrd hin one
    obtain ⟨hm2, hs2, hn2⟩ := follow_walk_moves MI hlaw k L rest hm1.staged (hm1.keeps.stageLen hL hlaw)
      (hm1.keeps.rowsShort hrd) (hs1 _ _ (Or.inl rfl))
    exact ⟨hm1.trans hm2, hs2, hn2⟩
  | .done (one := one) .. =>
    intro hk hL hrd hin
    exact ⟨(one_name_moves MI hlaw k L _ _ _ _ _ ask hk hL hrd hin one).1, stepIn_done L,
      fun _ _ h => by cases h⟩
  | .missing (one := one) .. =>
    intro hk hL hrd hin
    obtain ⟨hm1, hs1⟩ := one_name_moves MI hlaw k L _ _ _ _ _ ask hk hL hrd hin one
    exact ⟨hm1, hs1, fun _ _ h => by cases h⟩
  | .full (one := one) .. =>
    intro hk hL hrd hin
    exact ⟨(one_name_moves MI hlaw k L _ _ _ _ _ ask hk hL hrd hin one).1, stepIn_err L _,
      fun _ _ h => by cases h⟩
  | .out .. =>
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
