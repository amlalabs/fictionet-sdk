import LinkLayer.Effect.Header
import LinkLayer.Effect.ReceiveLimit.EgressPrepare
import LinkLayer.Effect.ReceiveLimit.EgressPull
import LinkLayer.Effect.ReceiveLimit.EgressWake
import LinkLayer.Effect.Wrap
import LinkLayer.Lemmas.Arp.Hint.Header
import LinkLayer.Lemmas.BareIp.Call
import LinkLayer.Lemmas.BareIp.Inv
import LinkLayer.Top.BarePull
import LinkLayer.Top.Form.BareIp.Rel
import LinkLayer.Top.ReceiveLimit

/-! # A bare IP link has no frame of its own

`BareQuiet s` is what a link on the IP medium keeps of its relation when the log and the receive limit
are left out. Each call an egress step makes of the link keeps it, `prepare` offers nothing,
`header` answers at once, and `wrap` writes nothing. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerBareIp LinkEffect LinkReceiveLimit

set_option autoImplicit false

namespace LinkLayerForm

open LinkLayerTop (limited)
unseal limited

variable {lm : _root_.Link.Calls.LinkMemory}

def BareQuiet (s : lm.State) : Prop := ∃ c q, BareIpInv (ahead := True) c (limited core.num.Usize.MAX s) q

variable {s s' : lm.State}

theorem BareQuiet.medium (quiet : BareQuiet s) : s.medium = .Ip := by
  obtain ⟨_, _, inv⟩ := quiet
  exact inv.medium

theorem BareQuiet.of_limited {limit : Usize} (quiet : BareQuiet (limited limit s)) : BareQuiet s := quiet

theorem BareIpLogRel.quiet {ahead : Prop} {c₀ : _root_.Link.Calls.Config} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpLogRel ahead c₀ (limited core.num.Usize.MAX s) l h) : BareQuiet s := by
  obtain ⟨_, body⟩ := rel
  exact ⟨_, _, body.inv.to_ahead⟩

theorem BareQuiet.advance {now : U64} (quiet : BareQuiet s) (ran : Link.advance lm.mem s now = ok s') :
    BareQuiet s' ∧ s'.device_mtu = s.device_mtu ∧ s'.owed_up_len = s.owed_up_len := by
  obtain ⟨_, _, inv⟩ := quiet
  obtain rfl := Library.ok_inj ((advance_eq lm.mem s now).symm.trans ran)
  exact ⟨⟨_, _, (bare_log_tick inv now).2.2.2⟩, rfl, rfl⟩

theorem BareQuiet.prepare {now : U64} {offer} (quiet : BareQuiet s)
    (ran : lm.layer.prepare s now = ok (offer, s')) :
    offer = none ∧ BareQuiet s' ∧ s'.device_mtu = s.device_mtu ∧ s'.owed_up_len = s.owed_up_len := by
  obtain ⟨_, _, inv⟩ := quiet
  obtain ⟨rfl, moved⟩ := Library.ok_pair_inj ((bare_prepare_none inv now).symm.trans (unlimited_prepare ran).1)
  refine ⟨rfl, ⟨_, _, moved ▸ (bare_log_tick inv now).2.2.2⟩, (congrArg Link.device_mtu moved).symm,
    (congrArg Link.owed_up_len moved).symm⟩

/-- A frame over IPv4 goes now if it fits the device, and no frame has to wait. -/
theorem BareQuiet.header {request : fictionet_interface_packets.Frame U32} {answer} (quiet : BareQuiet s)
    (ran : lm.layer.header s request = ok (answer, s')) :
    s' = s ∧ ((∃ why, answer = .Never why ∧
        ∀ a, request.next_hop = .V4 a → s.device_mtu.val < request.bytes.val) ∨
      answer = .Now ⟨0#usize, (), 0#usize⟩) := by
  have run := (header_effect lm.mem s request answer).mp (header_answer_of_ok lm.mem s s' request answer ran)
  refine ⟨?_, ?_⟩
  · have again := LinkLayerArp.header_bare_state s request quiet.medium answer run
    exact (Library.ok_pair_inj (ran.symm.trans again)).2
  cases run with
  | disabledV6 off => exact .inl ⟨_, rfl, fun a hop => by simp [v6DisabledHop, hop] at off⟩
  | tooLarge _ big => exact .inl ⟨_, rfl, fun a hop => by simpa [sendMtu, hop] using big⟩
  | bare => exact .inr rfl
  | v4 _ ethernet | v6 _ _ ethernet => rw [quiet.medium] at ethernet; cases ethernet

/-- `wrap` leaves the link and the octets as they were. -/
theorem BareQuiet.wrap {now : U64} {request : fictionet_interface_packets.Frame U32} {out out' : Slice U8}
    (quiet : BareQuiet s) (ran : lm.layer.wrap s now request out = ok (s', out')) : s' = s ∧ out' = out :=
  Library.ok_pair_inj (ran.symm.trans (LinkEffect.wrap_bare lm.mem quiet.medium now request out))

/-- The link asks for a call at once when it has a notice for IP, else never. -/
theorem BareQuiet.wake (quiet : BareQuiet s) :
    lm.layer.wake s = ok (if s.owed_up_len > 0#usize then 0#u64 else core.num.U64.MAX) := by
  obtain ⟨_, _, inv⟩ := quiet
  exact (unlimited_wake s).symm.trans (bare_wake_eq inv)

/-- With no notice for IP a pull hands nothing up, and there is none after it. -/
theorem BareQuiet.pull {now : U64} {answer} (quiet : BareQuiet s) (none_ : s.owed_up_len = 0#usize)
    (ran : lm.takes.pull s now = ok (answer, s')) :
    answer = .Nothing ∧ BareQuiet s' ∧ s'.owed_up_len = 0#usize ∧ s'.device_mtu = s.device_mtu := by
  obtain ⟨_, _, inv⟩ := quiet
  have ran := (unlimited_pull ran).1
  have held := bare_pull_idle inv now ran
  cases answer with
  | Nothing =>
    refine ⟨rfl, and_left_comm.mp ⟨held.2.trans held.1, ?_⟩⟩
    rcases pull_nothing_read lm.mem _ now ran with ⟨_, _, same⟩ | owed
    · exact ⟨⟨_, _, same ▸ inv⟩, (congrArg Link.device_mtu same :)⟩
    · cases (pull_owed_effect lm.mem _ _ _ _).mp owed with
      | nothing passes _ =>
        obtain ⟨idle, idleArp⟩ := LinkLayerTop.bare_passes_idle inv now
        cases Library.ok_inj (idle.symm.trans passes.timers)
        have moved : BareIpInv (ahead := True) _ (advancedLink (limited core.num.Usize.MAX s) now) _ := (bare_log_tick inv now).2.2.2
        have same := Library.ok_inj (idleArp.symm.trans passes.arp)
        exact ⟨⟨_, _, same ▸ moved⟩, (congrArg Link.device_mtu same.symm :)⟩
  | Up _ => exact (held none_).elim
  | Taken => exact held.elim

#print axioms BareIpLogRel.quiet
#print axioms BareQuiet.advance
#print axioms BareQuiet.prepare
#print axioms BareQuiet.header
#print axioms BareQuiet.wrap
#print axioms BareQuiet.wake
#print axioms BareQuiet.pull

end LinkLayerForm
