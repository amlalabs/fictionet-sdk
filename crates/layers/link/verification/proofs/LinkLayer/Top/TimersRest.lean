import LinkLayer.Effect.Entry
import LinkLayer.Effect.WrapResolved
import LinkLayer.Lemmas.NoHangs.PrepareNone
import LinkLayer.Top.Ahead
import LinkLayer.Top.Deps.Wrap
import LinkLayer.Top.Form.Ethernet.Meets
import LinkLayer.Top.Form.Late
import LinkLayer.Top.ReceiveLimit
import LinkLayer.Top.StationKept

/-! # No timer of the link is due after a `prepare` that had nothing to send

`TimersRest s t`: at the time `t` no timer of Neighbor Discovery is due in the link `s`. Only an Ethernet with IPv6 has
such timers. A `prepare` that has nothing to send leaves it, also when a notice still waits for IP
(`LinkConfigRel.rests_of_prepare`), and a packet sent after it at the same time keeps it (`TimersRest.send_to`,
`TimersRest.wrap_resolved`). Then nothing is overdue at the next time (`LinkConfigRel.ahead_of_rests`), so that time is
no deadline (`Ahead.not_missed`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {s s' mid : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
  {t : U64} {rq : fictionet_interface_packets.Frame U32}

def TimersRest (s : lm.State) (t : U64) : Prop :=
  s.medium = .Ip ∨ s.device_mtu.val < 1280 ∨
    t.val ≤ s.now.val ∧ LinkLayerNdCore.RowsQuiet s ∧ ∃ c q, StateInv c s q

/-- It does not read the receive limit. -/
theorem TimersRest.any_limit {limit : Usize} : TimersRest (LinkLayerTop.limited limit s) t ↔ TimersRest s t := by
  rw [LinkLayerTop.limited]
  constructor <;> refine fun rests => rests.imp id (.imp id fun ⟨here, rows, c, q, inv⟩ =>
    ⟨here, rows.unread rfl, c, q, { inv with notice_places := inv.notice_places.same rfl rfl }⟩)

theorem LinkConfigRel.rests_of_prepare (rel : LinkConfigRel c₀ s l h) (run : lm.layer.prepare s t = ok (none, s'))
    (never : s'.deferred = .Never) (early : t.val < U64.max) : TimersRest s' t := by
  obtain ⟨_, _, _, ran, after, -⟩ := (linkConfigRel_logsOwn c₀).prepare t rel
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (ran.symm.trans run)
  have rows := rel.quiet_of_prepare run (by rw [never]; rfl)
  obtain ⟨_, body⟩ := rel
  obtain ⟨_, clock, -⟩ := LinkNoHangs.prepare_none_read body.inv body.solicit_at run
  obtain ⟨_, body'⟩ := after
  refine .inr (.inr ⟨?_, rows, _, _, body'.inv⟩)
  rw [clock, LinkEffect.advancedNow_val]
  omega

/-- Choosing the station of the next hop writes the hint alone. -/
private theorem header_inv {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {answer}
    (inv : StateInv c s q) (header : lm.layer.header s rq = ok (answer, mid)) : StateInv c mid q := by
  obtain ⟨frame, coherent⟩ := LinkLayerArp.header_preserves_coherent (.of_stateInv inv) header
  rw [frame]
  exact LinkLayerArp.stateInv_with_hint inv _ (by rwa [← frame])

theorem TimersRest.header {answer} (rests : TimersRest s t) (header : lm.layer.header s rq = ok (answer, mid)) :
    TimersRest mid t := by
  have frame := LinkEffect.header_frame lm.mem header
  refine rests.imp ?_ (.imp ?_ fun ⟨here, rows, c, q, inv⟩ => ⟨?_, rows.unread ?_, c, q, header_inv inv header⟩)
  all_goals rw [frame]
  all_goals first | exact id | exact here | rfl

theorem TimersRest.send_to {answer : SendTo} (rests : TimersRest s t)
    (sent : Link.send_to lm.mem s rq = ok (answer, mid)) : TimersRest mid t :=
  let ⟨_, header⟩ := LinkEffect.header_of_send_to lm.mem _ _ _ _ sent
  rests.header header

/-- Writing the frame for the station `send_to` chose. A neighbor whose entry was STALE starts its DELAY now. -/
theorem TimersRest.wrap_resolved {mac : Std.Array U8 6#usize} {out out' : Slice U8} (rests : TimersRest s t)
    (sent : Link.send_to lm.mem s rq = ok (.Now mac, mid))
    (run : Link.wrap_resolved lm.mem mid t rq mac out = ok (s', out')) : TimersRest s' t := by
  have ready := rests.send_to sent
  have later := LinkLayerTop.StationLater.wrap_resolved run
  cases (LinkEffect.wrap_resolved_effect lm.mem _ _ _ _ _ _).mp run with
  | bare | v4 => exact ready
  | v6 ethernet hop wrapped =>
    by_cases small : mid.device_mtu.val < 1280
    · exact .inr (.inl (by rwa [show s'.device_mtu = mid.device_mtu from congrArg (·.1) later.1]))
    obtain ⟨here, rows, -⟩ := (ready.resolve_left (by simp [ethernet])).resolve_left small
    obtain ⟨_, header⟩ := LinkEffect.header_of_send_to lm.mem _ _ _ _ sent
    have frame := LinkEffect.header_frame lm.mem header
    rw [frame] at small
    replace ethernet : s.medium = .Ethernet := by rwa [frame] at ethernet
    obtain ⟨-, -, _, _, inv⟩ := (rests.resolve_left (by simp [ethernet])).resolve_left small
    have answer := (LinkEffect.send_to_header lm.mem _ _ _ _ (LinkLayerArp.ethernet_send_to_prepared ethernet sent)).2
    obtain ⟨used, other⟩ := LinkLayerTop.header_v6_usable inv hop (LinkEffect.header_answer_of_ok lm.mem _ _ _ _ answer)
    obtain ⟨_, _, _, _, _, _, post⟩ := LinkLayerNdCore.wrapping6_spec (header_inv inv header) (Machines.callNow t) _ out
      used other
    obtain rfl := Library.ok_inj (post.run.symm.trans wrapped)
    exact .inr (.inr ⟨here.trans later.2,
      post.quiet (by rw [Machines.callNow_val]; omega) rows, _, _, post.post.2.2⟩)

/-- Nothing is overdue at the next time. The link's own clock may be behind its log, whose time is `now`. -/
theorem LinkConfigRel.ahead_of_rests {now : U64} (rel : LinkConfigRel c₀ { s with now } l h) (none_ : NoAnycast l)
    (le : s.now.val ≤ now.val) (le' : now.val ≤ t.val) (rests : TimersRest s t) : Ahead c₀ l (t.val + 1) := by
  obtain ⟨_, body⟩ := id rel
  rcases rests with ip | small | ⟨here, rows, -⟩
  · cases ip.symm.trans body.inv.medium
  · have mtu : 1280 ≤ s.device_mtu.val := body.inv.mtu_bounds.1.trans body.inv.mtu_bounds.2
    omega
  · obtain rfl : s.now = now := UScalar.eq_of_val_eq (by omega)
    obtain rfl : t = s.now := UScalar.eq_of_val_eq (by omega)
    exact rel.ahead_of_quiet rows none_

/-- A time at which nothing is overdue is not one the log had to be finished before. -/
theorem Ahead.not_missed {cs : LinkConfigState} {t t' : Nat} (ahead : Ahead c₀ l t)
    (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (settled : Finishes c₀ cs t ∨ TooLate c₀ cs t) (can : (linkConfigRfc c₀).Recoverable l t') :
    (linkConfigRfc c₀).Recoverable l t := by
  rcases settled with finishes | missed | ⟨overdue, -⟩
  · exact finishes.recoverable runs
  · exact absurd can (linkConfig_missedDeadline_not_recoverable runs missed t')
  · exact absurd overdue (ahead _ cs runs _)

#print axioms LinkConfigRel.rests_of_prepare
#print axioms TimersRest.wrap_resolved
#print axioms LinkConfigRel.ahead_of_rests
#print axioms Ahead.not_missed

end LinkLayerForm
