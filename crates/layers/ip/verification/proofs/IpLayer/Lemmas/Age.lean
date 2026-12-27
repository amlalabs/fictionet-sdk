import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Lemmas.PmtuHeld
import IpLayer.Lemmas.SpecFields.HostStep
import IpLayer.Lemmas.Id4.IdsStep

/-! # The host clock moves on: the learned path MTUs age (`Whole.Ev.age`)

`IpInv` keeps the learned path MTUs that hold at the host's clock. When a call
moves the clock from `s.host.now` to a later `now'`, the estimates that expired
in between are forgotten in the RFC state by one silent `age` event at
`now'` (RFC 1191 6.3, RFC 8201 5.3), and `IpInv` holds of the moved clock and
the aged state (`ip_age`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerAge

/-- Of the estimates related at `early`, the ones that count at the later `late` are the ones related
there. -/
theorem related_later {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {count link early late : Nat} {before after : List PathEntry}
    (was : Pmtu6Related mem h count link early before) (is : Pmtu6Related mem h count link late after)
    (le : early ≤ late) :
    after = before.filter (IpLayerPmtu.keep6At late h.config.path_mtu_expiry_ms.2) := by
  obtain ⟨entries, view, _, paths, _⟩ := was
  obtain ⟨entries', view', _, paths', _⟩ := is
  obtain rfl : entries = entries' := Library.ok_inj (view.read.symm.trans view'.read)
  rw [paths, paths', IpLayerPmtu.pmtuPaths_held6_age le]

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The RFC state `qa` after the silent event `ev` at `t` forgot the learned estimates that
expired by `t`. -/
structure AgeAt
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (t : Nat)
    (ev : Whole.Ev) (qa : Whole.State) : Prop where
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev qa
  below_nil : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev = []
  above_nil : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev = []
  up_nil : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = []
  down_nil : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev = []
  time_eq : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t
  inv : IpInv mem c e4 e6 g4 g6 s qa
  aged_eq : qa.aged = t
  /-- The event is an `age` at `t`. -/
  is_age : ∃ keep4 keep6, ev = .age t keep4 keep6
  /-- Only the learned estimates and the time they were aged change. -/
  state_eq : qa = { q with pmtu4 := qa.pmtu4, paths := { q.paths with paths := qa.paths.paths },
                           aged := t }

/-- Ageing the estimates touches no counter of IPv4 Identifications. -/
theorem AgeAt.silent4 {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q qa : Whole.State}
    {t : Nat} {ev : Whole.Ev} (aged : AgeAt mem c e4 e6 g4 g6 s q t ev qa) : ev.Silent4 := by
  obtain ⟨_, _, rfl⟩ := aged.is_age
  trivial

/-- **The host ages its estimates.** From `IpInv`, at any `t` between the time the estimates
were last aged and the host clock, one silent `age` event at `t` forgets exactly the learned
estimates expired by `t`, and `IpInv` holds after it. -/
theorem ip_age
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (t : Nat) (after : q.aged ≤ t)
    (by_now : t ≤ s.host.now.val) :
    ∃ ev qa, AgeAt mem c e4 e6 g4 g6 s q t ev qa := by
  obtain ⟨entries4, view4, cache4, floor4, times4⟩ := hinv.pmtu4
  obtain ⟨entries6, view6, count6, paths6, table6⟩ := hinv.pmtu
  let keep4 := IpLayerPmtu.keep4At entries4 t s.host.config.path_mtu_expiry_ms.1
  let keep6 := IpLayerPmtu.keep6At t s.host.config.path_mtu_expiry_ms.2
  let qa : Whole.State :=
    { q with pmtu4 := Whole.Pmtu4Cache.keep q.pmtu4 keep4
             paths := { q.paths with paths := q.paths.paths.filter keep6 }
             aged := t }
  have floor6 : 300000 ≤ s.host.config.path_mtu_expiry_ms.2.val := by
    have := hinv.expiry6Min; rw [← hinv.cfgEq] at this; exact this
  have aged : Whole.Aged q t keep4 keep6 qa := by
    refine ⟨fun i hdrop hsome => IpLayerPmtu.keep4At_dropped cache4 times4 i hdrop hsome,
      fun e he hdrop => ?_, rfl⟩
    rw [paths6] at he
    exact IpLayerPmtu.keep6At_dropped floor6 _ 0 e he hdrop
  refine ⟨.age t keep4 keep6, qa,
    { step := aged, below_nil := rfl, above_nil := rfl, up_nil := rfl, down_nil := rfl,
      time_eq := rfl, inv := ?_, aged_eq := rfl, is_age := ⟨keep4, keep6, rfl⟩, state_eq := rfl }⟩
  refine IpInvFrame.inv_frame hinv [] [.paths, .pmtu4, .aged] (by ip_frame_same) (by ip_frame_same) ?_
  ip_frame_rest
  case agedLe => exact by_now
  case paths =>
    obtain ⟨failed, shape, routes, redirect⟩ := hinv.paths
    exact ⟨failed, fun e he => shape e (List.mem_of_mem_filter he), routes, redirect⟩
  case pmtu =>
    refine ⟨entries6, view6, count6, ?_, table6⟩
    change q.paths.paths.filter keep6 = _
    rw [paths6]
    exact (IpLayerPmtu.pmtuPaths_held6_age after _).symm
  case pmtu4 =>
    refine ⟨entries4, view4, ?_, floor4, IpLayerPmtu.times4_later after times4⟩
    change IpLayerPmtu.estimates4 (Whole.Pmtu4Cache.keep q.pmtu4 keep4) = _
    rw [IpLayerPmtu.estimates4_keep, cache4]
    exact (IpLayerPmtu.ipv4CacheAtN_age after _ _ _).symm

/-- An `age` event reads and changes only the learned estimates: it steps the same way whatever
reassembly is held. -/
theorem age_step_held {hc : HostConfig} {ch : Choices} {q q' : Whole.State} {ev : Whole.Ev} {t : Nat}
    (isAge : ∃ keep4 keep6, ev = .age t keep4 keep6) (held : Option Key)
    (step : Whole.Step hc ch q ev q') :
    Whole.Step hc ch { q with held := held } ev { q' with held := held } := by
  obtain ⟨keep4, keep6, rfl⟩ := isAge
  obtain ⟨dropped4, dropped, after⟩ := step
  exact ⟨dropped4, dropped, by rw [after]⟩

end IpLayerAge
