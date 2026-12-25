import IpLayer.Effect.Ip.Deferred
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Effect.PathMtuClock
import IpLayer.Lemmas.Expire
import IpLayer.Lemmas.Host.StaticRouteLifetime
import IpLayer.Top.Join.ReleaseToldParts
import IpLayer.Top.Rfc.NoticeAddress

/-! # The IPv4 settings and the Redirect in force, over the calls of IP

No call but a configuration changes the settings. Of the calls that are no arrival, only a send may end the Redirect in
force, and none brings one. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerWire IpLayerMoves
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- The IPv4 addresses, routes and default gateway that a host was given, and the limits of its tables. -/
def given4 (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  ((h.v4, h.v4_len), (h.routes4, h.routes4_len), h.config.gateway4, h.route_limits, h.address_limits)

/-- Those, and the Redirect in force. -/
def held4 (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) := (given4 h, redirOf h)

private theorem settings_given4 (same : hostSettings h' = hostSettings h) : given4 h' = given4 h := by
  simp only [hostSettings, Prod.mk.injEq] at same
  simp only [given4, same]

private theorem moved_held4 (moves : HostMoves now h h') : held4 h' = held4 h :=
  Prod.ext (settings_given4 moves.settings) (moves.redirect.resolve_right (·.1))

/-- The run `x` answers `a` first, whatever comes with it. -/
private theorem answers_fst {α β δ : Type} {x : Result (α × δ)} {k : α → δ → Result β} {P : β → Prop} {a : α}
    (first : ∀ r, x = ok r → r.1 = a) (h : ∀ d r, k a d = ok r → P r) : ∀ r, Std.bind x (Std.uncurry k) = ok r → P r :=
  answers_bind_pair fun b d ran => by cases first (b, d) ran; exact h d

/-- An arrival changes no setting. -/
theorem arrive_given4 (laws : MemLaws mem) {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (ran : (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
      mem).arrive ip now below = ok (a, ip')) : given4 ip'.host = given4 ip.host :=
  (settings_given4 (ip_arrive_moves laws ran).1.moves.host.settings :)

private theorem ticked {t : U64} (ran : Host.tick mem h now = ok (t, h')) : held4 h' = held4 h :=
  moved_held4 (host_tick_moves ran).1

private theorem owed_only {x : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)} (ran : x = ok h')
    (frame : x = Std.bind x fun r => ok (withOwed h (hostOwed r))) : held4 h' = held4 h := by
  rw [ran, bind_ok] at frame
  rw [Library.ok_inj frame]
  rfl

theorem path_mtu_clock_held4 (ran : Host.path_mtu_clock mem h now = ok h') : held4 h' = held4 h := by
  rw [IpLayerPmtu.path_mtu_clock_eq] at ran
  split at ran
  · obtain ⟨_, tick, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact ticked tick
  · cases Library.ok_inj ran; rfl

theorem refused_held4 {why}
    (ran : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
      mem ip now why = ok ip') : held4 ip'.host = held4 ip.host := by
  walk ran ip'
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
  answer_steps
  · rfl
  · exact (owed_only ‹_› (v6_refused_owed ..)).trans (ticked ‹_›)
  · exact (owed_only ‹_› (v4_refused_owed ..)).trans (ticked ‹_›)

theorem release_held4 {why : Option (Option Refused)}
    (ran : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem ip now why = ok ip') :
    held4 ip'.host = held4 ip.host := by
  walk ran ip'
  refine answers_bind fun host answered => answers_bind fun _ _ => answers_ok ?_
  show held4 host = _
  walk answered host
  answer_steps
  all_goals first
    | rfl
    | exact fun _ ran => (owed_only ran (v4_refused_owed ..)).trans (ticked ‹_›)
    | exact fun _ ran => (owed_only ran (v6_refused_owed ..)).trans (ticked ‹_›)

theorem prepare_held4 (laws : MemLaws mem) {out}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem ip now = ok out) :
    held4 out.2.host = held4 ip.host := by
  walk ran out
  refine answers_bind fun _ _ => answers_bind fun _ _ => answers_bind fun _ _ => answers_bind fun clocked clock => ?_
  have clocks : held4 clocked = held4 ip.host := by
    walk clock clocked
    answer_steps
    · exact fun _ ran => (moved_held4 (host_set_now_moves ran) :)
    · rfl
  refine answers_bind fun fields waited => answers_bind fun aged age => ?_
  have ages : held4 aged = held4 clocked := by
    refine (path_mtu_clock_held4 age).trans ?_
    clear age
    walk waited fields
    answer_steps
    all_goals first
      | rfl
      | exact (ticked ‹Host.tick mem clocked _ = _› :)
  refine answers_bind fun settled settle => ?_
  have settles : held4 settled = held4 aged := by
    walk settle settled
    answer_steps
    · exact fun _ ran => moved_held4 (host_settle_owed_moves ran)
    · rfl
  refine answers_bind fun expired expire => ?_
  have expires : held4 expired.host = held4 settled := by
    walk expire expired
    answer_steps
    all_goals first
      | rfl
      | exact fun _ ran => moved_held4 (ip_expire_moves laws ran).host
  rw [← clocks, ← ages, ← settles, ← expires]
  answer_steps
  all_goals first
    | rfl
    | (rename_i unblocked; rw [IpEffect.ip_unblocked_effect] at unblocked; cases Library.ok_inj unblocked; rfl)

private theorem cache_hop4_held4 {source destination : U32} {tos : U8}
    (ran : Host.cache_hop4 mem h source destination tos = ok h') :
    given4 h' = given4 h ∧ (redirOf h' = redirOf h ∨ redirOf h' = none) := by
  walk ran h'
  refine answers_bind_pair fun _ set read => ?_
  have stays : set = h.redirect4_set ∨ set = false := by
    split at read
    · obtain ⟨_, inner, read⟩ := Library.bind_ok_inv read
      cases Library.ok_inj read
      grind
    · cases Library.ok_inj read; exact .inl rfl
  answer_steps
  all_goals rcases stays with rfl | rfl
  all_goals first
    | exact ⟨rfl, .inl rfl⟩
    | exact ⟨rfl, .inr rfl⟩

private theorem wrap6_held4 {tos protocol hops : U8} {source destination : Array U8 16#usize} {room out}
    (ran : wrap6 mem h tos protocol hops source destination room = ok out) : held4 out.1 = held4 h := by
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  rfl

/-- A send may end the Redirect in force. -/
theorem wrap_held4 {request room out}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem ip now request room = ok out) :
    given4 out.1.host = given4 ip.host ∧ (redirOf out.1.host = redirOf ip.host ∨ redirOf out.1.host = none) := by
  walk ran out
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
  refine answers_bind fun _ _ => answers_bind fun _ _ => answers_fst (a := ip.host.config) ?_ fun _ => ?_
  · split <;> exact answers_ok rfl
  split <;> split
  · refine answers_bind fun _ _ => answers_bind fun _ _ => answers_bind fun host cached => ?_
    have caches : given4 host = given4 ip.host ∧ (redirOf host = redirOf ip.host ∨ redirOf host = none) := by
      walk cached host
      answer_steps
      · exact fun _ ran => (cache_hop4_held4 ran :)
      · exact ⟨rfl, .inl rfl⟩
    answer_steps <;> exact caches
  · exact answers_ok ⟨rfl, .inl rfl⟩
  · exact answers_ok ⟨rfl, .inl rfl⟩
  · refine answers_bind fun host clock => answers_bind_pair fun _ _ written => answers_ok ?_
    suffices same : held4 host = held4 ip.host from
      have ⟨given, redirect⟩ := Prod.mk.inj ((wrap6_held4 written).trans same)
      ⟨given, .inl redirect⟩
    clear written
    walk clock host
    answer_steps
    · exact fun _ ran => (moved_held4 (host_set_now_moves ran) :)
    · rfl

theorem want_held4 {request}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want mem ip now request = ok ip') :
    held4 ip'.host = held4 ip.host := by
  walk ran ip'
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
  refine answers_bind fun _ _ => answers_bind fun _ _ => answers_bind fun _ _ => answers_ite (fun _ => ?_) fun _ => answers_ok rfl
  refine answers_bind fun _ _ => ?_
  split
  · split
    · refine answers_bind fun _ _ => answers_bind fun _ _ => answers_bind fun _ _ =>
        answers_fst (a := ip.host.config) ?_ fun _ => ?_
      · split
        · exact answers_ok rfl
        · refine answers_bind fun _ _ => answers_fst (a := ip.host.config) ?_ fun _ => answers_bind fun _ _ => answers_ok rfl
          answer_steps <;> rfl
      · answer_steps <;> rfl
    · answer_steps <;> rfl
  · answer_steps <;> rfl

theorem emit_held4 {out out'}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit mem ip now out = ok (ip', out')) :
    held4 ip'.host = held4 ip.host := by
  obtain ⟨_, tick, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact (ticked tick :)

theorem unsent_held4 {why}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem ip now why = ok ip') :
    held4 ip'.host = held4 ip.host := by
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  rfl

theorem deferred_for_held4 {retry}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for mem ip now retry = ok ip') :
    held4 ip'.host = held4 ip.host := by
  walk ran ip'
  refine answers_bind fun _ deferred => answers_bind fun _ _ => ?_
  obtain ⟨_, effect, _⟩ := IpEffect.ip_deferred_effect mem ip now
  cases Library.ok_inj (effect.symm.trans deferred)
  answer_steps <;> rfl

theorem path_too_big_held4 {lesson} (ran : Ip.path_too_big mem ip now lesson = ok ip') :
    held4 ip'.host = held4 ip.host := by
  obtain ⟨_, _, tick⟩ := tick_ok mem ip.host now
  rw [told_paths_only mem tick ran]
  exact (ticked tick :)

end IpLayerTop
