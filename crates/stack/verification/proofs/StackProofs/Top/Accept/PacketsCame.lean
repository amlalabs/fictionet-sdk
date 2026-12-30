import StackProofs.Top.Accept.StationsRedirect
import StackProofs.Top.Control.AnsweredLog

/-! # The packets that IP answers are ones the ledger has

`CameBy` says that by the time of each event that IP recorded, the ledger has the frames of the IPv4 packets that came
until then. So a message whose next hop was chosen at `t` answers a frame that came at `t` or before
(`CameBy.chosen`). -/

open Aeneas Aeneas.Std Result fictionet_core
open FictionetSpec.Ip FictionetSpec.Ip.Host
open fictionet_layer_ip IpLayerTop
open RfcFormIpReading (ipWire)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

/-- The ledger has a frame of the IPv4 packet `p` that came by the millisecond `t`. -/
def FrameBy (got : List (Int × List U8)) (t : Nat) (p : List UInt8) : Prop :=
  ∃ came ∈ got, _root_.Link.Eth.carried (came.2.map _root_.Link.ofWire) = some (_root_.Link.Eth.etherTypeIPv4, p) ∧
    came.1.toNat / 1000 ≤ t

/-- By the time of each event of IP, the ledger has the packets that came until then. -/
def CameBy (c₀ : Config) (log : List IpNativeRoutedEv) (got : List (Int × List U8)) : Prop :=
  ∀ before e after t, log = before ++ e :: after → ipNativeRoutedTime c₀ e = some t →
    ∀ p, Came4 ((before ++ [e]).flatMap (ipNativeRoutedBelow c₀)) p → FrameBy got t p

variable {c₀ : Config} {start : IpEvolvedState → Prop} {log more : List IpNativeRoutedEv}
  {got got' : List (Int × List U8)} {f : StackBoundary.Frame} {t : U64}

private theorem came4_grows {part whole : List Whole.Below} (sub : part ⊆ whole) {p : List UInt8} (came : Came4 part p) :
    Came4 whole p :=
  came.imp fun _ there => sub there

/-- Events at `T` keep it, when all that came is in the ledger by then. -/
theorem CameBy.grow (held : CameBy c₀ log got) (sub : got ⊆ got') {T : Nat}
    (at_ : ∀ e ∈ more, ∀ t, ipNativeRoutedTime c₀ e = some t → t = T)
    (all : ∀ p, Came4 ((log ++ more).flatMap (ipNativeRoutedBelow c₀)) p → FrameBy got' T p) :
    CameBy c₀ (log ++ more) got' := by
  intro before e after t split time p came
  by_cases new : log.length ≤ before.length
  · obtain ⟨done, rfl⟩ : log <+: before := List.prefix_of_prefix_length_le ⟨more, split⟩ ⟨_, rfl⟩ new
    rw [List.append_assoc, List.append_cancel_left_eq] at split
    rw [at_ e (by simp [split]) t time]
    refine all p (came4_grows ?_ came)
    rw [split]
    intro x there
    simp only [List.flatMap_append, List.flatMap_cons, List.mem_append, List.flatMap_nil, List.not_mem_nil, or_false] at there ⊢
    tauto
  · obtain ⟨rest, rfl⟩ : before ++ [e] <+: log :=
      List.prefix_of_prefix_length_le ⟨after, by simp [split]⟩ ⟨more, rfl⟩ (by simp; omega)
    obtain ⟨frame, there, is⟩ := held before e rest t (by simp) time p came
    exact ⟨frame, sub there, is⟩

/-- **A message for one station, with its hop chosen at `t`, answers a frame that came by then.** -/
theorem CameBy.chosen {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
    {st : IpEvolvedState} (held : CameBy c₀ log got)
    (run : AccountedLog c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) log st) (mtu : 34 ≤ c₀.mtu.val)
    (chosen : ChosenAt c₀ log f t) (version : byteAt f.bytes 0 / 16 = 4) (station : v4Dst f.bytes / 2 ^ 28 ≠ 14) :
    ∃ p, FrameBy got t.val p ∧ Answers4 p f.bytes := by
  obtain ⟨before, e, after, done, late, rest, is_, outside, ⟨g, made, same⟩, split, at_⟩ := chosen
  have bytes : g.bytes = f.bytes := congrArg Prod.fst same
  have link : insideOnly e = false := by
    cases e with
    | inHost => exact absurd rfl (outside _ _ _)
    | _ => rfl
  rw [← bytes] at version station ⊢
  obtain ⟨⟨te, time⟩, p, came, answers⟩ := run.answers mtu is_ link made version station
  refine ⟨p, ?_, answers⟩
  have inside : e ∈ done ++ [late] := by
    cases done with
    | nil => exact List.mem_singleton.mpr (List.cons.inj split).1
    | cons _ _ => rw [(List.cons.inj split).1]; exact List.mem_cons_self
  rcases at_ with chose | ⟨clock, before_⟩
  · refine held (before ++ done) late rest t (by rw [is_, split, List.append_assoc]) (ipMovesTo_some chose) p (came4_grows ?_ came)
    intro x there
    simp only [List.mem_flatMap] at there ⊢
    obtain ⟨y, among, shows⟩ := there
    refine ⟨y, ?_, shows⟩
    rw [List.append_assoc]
    rcases List.mem_append.mp among with old | one
    · exact List.mem_append_left _ old
    · exact List.mem_append_right _ (List.mem_singleton.mp one ▸ inside)
  · have known : e ∈ done := by
      rcases List.mem_append.mp inside with old | one
      · exact old
      · obtain rfl := List.mem_singleton.mp one
        cases e with
        | evolved e => cases e <;> first | (cases time; done) | cases clock
        | _ => cases clock
    obtain ⟨frame, there, carries, since⟩ := held before e after te is_ time p came
    exact ⟨frame, there, carries, since.trans (before_ e (List.mem_append_right _ known) te
        ((ipMovesTo_outside (taken_of_outside link)).trans time))⟩

/-- A hop is chosen at the time of an event, or at the clock of a change of the settings. -/
theorem _root_.IpLayerTop.ChosenAt.le {T : Nat} (chosen : ChosenAt c₀ log f t)
    (times : ∀ e ∈ log, ∀ t, ipMovesTo c₀ e = some t → t ≤ T)
    (clocks : ∀ e ∈ log, ∀ t, e.settingClock = some t → t.val ≤ T) : t.val ≤ T := by
  obtain ⟨before, e, after, done, late, rest, rfl, -, -, split, at_⟩ := chosen
  have there : late ∈ before ++ e :: after := by simp [split]
  exact at_.elim (times late there _) fun at_ => clocks late there t at_.1

#print axioms CameBy.grow
#print axioms CameBy.chosen

end StackAccept
