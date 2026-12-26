import StackProofs.Top.Glue.PollIpHeadFits
import IpLayer.Top.Join.RoomMade

/-! Room for the Echo Reply to a request that came in fragments, under any host invariant: a full
ring of owed messages drops the messages at its head that no longer fit their path. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Making room leaves the ring `ring`: the messages `drops` at its head are gone, `rest` is still
owed, and the invariant `Kept` holds. If the ring is still full, the head of `rest` fits its path at
`now`. -/
structure IpEchoRoom (Kept : StackDriven.IpState R MB → Whole.State → Prop) (c : Config)
    (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (ring : icmp.Icmp (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize))
    (drops rest : List StackBoundary.Frame) : Prop where
  run : (if s.host.icmp.len >= s.host.icmp.count then Host.settle_owed (ipMem R MB) s.host now else ok s.host) =
    ok { s.host with icmp := ring }
  room : RoomMade (hostOf c e4 e6 g4 g6) now.val c.path_mtu_expiry_ms.2 q drops rest (q.ring ≤ rest.length)
  kept : Kept { s with host := { s.host with icmp := ring } } { q with owed := rest }

/-- What `Host.settle_owed` does at `now` from `s` and `q`: the drops of the messages at the head, each an
`outTooBig` event at `t`, and the clock, which moves only with a drop. -/
def IpSettles (Kept : StackDriven.IpState R MB → Whole.State → Prop) (hc : HostConfig)
    (s : StackDriven.IpState R MB) (now : U64) (t : Nat) (q : Whole.State) : Prop :=
  ∃ (ring : icmp.Icmp (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize))
    (after : U64) (q' : Whole.State) (drops : List StackBoundary.Frame),
    Host.settle_owed (ipMem R MB) s.host now = ok { s.host with icmp := ring, now := after } ∧
    Machines.Rfc.Runs (· = q) (Whole.Step hc ipChoices) (drops.map (Whole.Ev.outTooBig t)) q' ∧
    Kept { s with host := { s.host with icmp := ring, now := after } } q' ∧
    (drops = [] → after = s.host.now ∧ ring = s.host.icmp) ∧
    (drops ≠ [] → after.val = max (min now.val (U64.max - 1)) s.host.now.val)

/-- At the host's own clock settling moves no clock. -/
theorem IpSettles.at_clock {Kept : StackDriven.IpState R MB → Whole.State → Prop} {hc : HostConfig}
    {s : StackDriven.IpState R MB} {now : U64} {t : Nat} {q : Whole.State} (settles : IpSettles Kept hc s now t q)
    (clock : now.val = s.host.now.val) (below : s.host.now.val < U64.max) :
    ∃ ring drops rest, Host.settle_owed (ipMem R MB) s.host now = ok { s.host with icmp := ring } ∧
      q.owed = drops ++ rest ∧ (∀ f ∈ drops, outgrown (q.cfg6 hc) q.paths f = true) ∧
      Kept { s with host := { s.host with icmp := ring } } { q with owed := rest } := by
  obtain ⟨ring, after, q', drops, run, runs, kept, none_, some_⟩ := settles
  have same : after = s.host.now := by
    by_cases empty : drops = []
    · exact (none_ empty).1
    · refine UScalar.eq_of_val_eq ?_
      rw [some_ empty, clock]
      have := below
      omega
  obtain ⟨owed, long, shape⟩ := outTooBig_runs runs drops rfl
  subst same
  rw [shape] at kept
  exact ⟨ring, drops, q'.owed, run, owed, long, kept⟩

/-- What the room reads of an invariant between the native host and the rule's state. -/
structure IpRoomReads (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) : Prop where
  config : s.host.config = c
  mtu : 68 ≤ c.mtu.val
  owed : Owes (ipMem R MB) s.host.icmp q.owed
  size : q.ring = s.host.icmp.count.val
  below : s.host.now.val < U64.max
  aged : q.aged ≤ s.host.now.val
  pmax : PayloadMax c e4 e6 g4 g6 s q
  pmtu : Pmtu6Related (ipMem R MB) s.host q.pmtu6Slots c.mtu.val q.aged q.paths.paths

/-- Room made at the host's own clock. `settle` says what `Host.settle_owed` does there from any state the
invariant relates to `s`; read once more from the state aged to `now` (`age`), it says where the drops
stop. -/
theorem ipEchoRoom_of_settle {Kept : StackDriven.IpState R MB → Whole.State → Prop} {c : Config}
    {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} {now : U64} {t : Nat}
    (reads : ∀ {s q}, Kept s q → IpRoomReads c e4 e6 g4 g6 s q)
    (kept : Kept s q) (clock : now.val = s.host.now.val)
    (age : ∃ qa, Kept s qa ∧ qa = { q with
      pmtu4 := qa.pmtu4, paths := { q.paths with paths := qa.paths.paths }, aged := now.val })
    (settle : ∀ {q}, Kept s q → IpSettles Kept (hostOf c e4 e6 g4 g6) s now t q) :
    ∃ ring drops rest, IpEchoRoom Kept c e4 e6 g4 g6 s q now ring drops rest := by
  have start := reads kept
  have held := start.owed.frames_len
  have size := start.size
  by_cases full : s.host.icmp.len >= s.host.icmp.count
  · obtain ⟨ring, drops, rest, run, owed, long, kept'⟩ := (settle kept).at_clock clock start.below
    obtain ⟨qa, keptA, shape⟩ := age
    obtain ⟨p4, pp, hp4, hpp⟩ : ∃ p4 pp, qa.pmtu4 = p4 ∧ qa.paths.paths = pp := ⟨_, _, rfl, rfl⟩
    rw [hp4, hpp] at shape
    subst shape
    obtain ⟨ringA, dropsA, restA, runA, owedA, longA, keptA'⟩ := (settle keptA).at_clock clock start.below
    have ring_eq : ringA = ring := congrArg Host.icmp (Library.ok_inj (runA.symm.trans run))
    subst ring_eq
    have sameParts : dropsA = drops ∧ restA = rest := by
      have both : dropsA ++ restA = drops ++ rest := owedA.symm.trans owed
      refine List.append_inj' both ?_
      have one := (reads keptA').owed.frames_len
      have two := (reads kept').owed.frames_len
      exact one.trans two.symm
    obtain ⟨rfl, rfl⟩ := sameParts
    have called : Machines.callNow now = now := by
      unfold Machines.callNow
      simp [show now.val < U64.max from clock ▸ start.below]
    obtain ⟨_, _, _, _, ⟨active, cut, check⟩, _⟩ :=
      host_settle_owed_post start.below (by rw [called]; exact run)
    obtain ⟨entries, view, _, before, _⟩ := start.pmtu
    have clockEq : now = s.host.now := UScalar.eq_of_val_eq clock
    have maxNow : core.cmp.impls.OrdU64.max now s.host.now = now := by
      apply UScalar.eq_of_val_eq
      rw [core.cmp.impls.OrdU64.max_val, clockEq, Nat.max_self]
    rw [called] at check
    dsimp only at cut check
    rw [maxNow] at check
    have cutAt : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
        entries { «end» := IpLayerPmtu.owedCount s.host } = ok active := by
      have joined := congrArg (fun r => r >>= fun slice => core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6) slice { «end» := IpLayerPmtu.owedCount s.host }) view.read
      rw [bind_tc_ok] at joined
      exact joined.symm.trans cut
    have counts : pp = q.paths.paths.filter (IpLayerPmtu.keep6At now.val c.path_mtu_expiry_ms.2) := by
      obtain ⟨_, viewA, _, after, _⟩ := (reads keptA).pmtu
      obtain rfl := Library.ok_inj (view.read.symm.trans viewA.read)
      refine after.trans ?_
      rw [before, ← start.config, IpLayerPmtu.pmtuPaths_held6_age (clock ▸ start.aged)]
    have fit : FitRest (hostOf c e4 e6 g4 g6) _ _ := FitRest.of_drops owedA longA fun f behind here => by
      have left := reads keptA'
      have owes : Owes (ipMem R MB) ringA (f :: behind) := here ▸ left.owed
      have fits := ip_head_fits_of_check left.mtu left.pmax left.pmtu rfl owes view.read cutAt check
      exact fits
    exact ⟨ringA, dropsA, restA,
      { run := by rw [ite_eq_left full, run]
        room :=
          { owed := owed
            full := fun _ => by
              have least : s.host.icmp.count.val ≤ s.host.icmp.len.val := full
              omega
            long := long
            stops := fun _ => fit.counting rfl rfl rfl (by unfold countingAt; rw [← counts]) rfl }
        kept := kept' }⟩
  · exact ⟨s.host.icmp, [], q.owed,
      { run := by rw [ite_eq_right full]
        room := .nil fun still => full (by
          show s.host.icmp.count.val ≤ s.host.icmp.len.val
          omega)
        kept := kept }⟩

end StackGlue.Poll
