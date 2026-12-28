import TcpLayer.Lemmas.ReceiveGives.LogOfCall
import TcpLayer.Top.Calls.CallOctets

/-! # What a call without an arrival does to the logs of a name

A call of the program in which nothing crosses TCP but calls of its user and their answers, none of them an OPEN: every event that it
adds to a name's record is no arrival and no OPEN (`still_in_call`). So the connection that the name had before the call gets, on its
log, the octets of the SENDs that TCP took and of the RECEIVEs that it answered, one call after the other (`octets_of_call`), and any
other connection of the name gets none. -/

open fictionet_interface_streams.tcp (TcpHostCall)
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopJoin TcpLayerReceiveGives

set_option autoImplicit false

namespace TcpTop

local notation "Msg" => fictionet_interface_datagrams.IcmpMessage

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
  {cookies : Option Cookie.Tag} {cs : Nat → List (Inc Msg)} {before more : List (HostEv Msg)}

/-- A name's event rebuilt from a SYN cookie comes with the ACK that carried the cookie (`CookieOpensOk`, RFC 4987 3.6). -/
theorem ack_of_rebuilt (reads : HostReads cfgOf secret tolPpm cfg (before ++ more) cs cookies) {nm : Nat} {x : Tagged Msg}
    (inside : .conn nm x ∈ more) (rebuilt : x.ev.isRebuilt = true) :
    ∃ y r m, .conn nm y ∈ more ∧ y.ev = .entry (.received r m) := by
  obtain ⟨-, -, -, -, -, -, -, opens, whole⟩ := reads.2
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp inside
  have at_ : (before ++ more)[before.length + i]? = some (.conn nm x) := by
    rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, at_]
  have later {j : Nat} {p : Option (Lookup.Pair Address)} {r : Rx} {m : RecvMore} (after : before.length ≤ j)
      (ack : (before ++ more)[j]? = some (.conn nm ⟨p, none, .entry (.received r m)⟩)) :
      ∃ y r m, .conn nm y ∈ more ∧ y.ev = .entry (.received r m) := by
    rw [List.getElem?_append_right after] at ack
    exact ⟨_, r, m, List.mem_of_getElem? ack, rfl⟩
  obtain ⟨e, is⟩ : ∃ e, x.ev = .rebuilt e := by cases ev : x.ev <;> first | exact ⟨_, rfl⟩ | (rw [ev] at rebuilt; cases rebuilt)
  rcases whole _ nm x e at_ is with ⟨r, m, rfl⟩ | ⟨s, sm, rfl, positive, x', r, m, first, syn⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, ack, -⟩ := opens _ nm x r m at_ is
    exact later (by omega) ack
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, ack, -⟩ := opens _ nm x' r m first syn
    exact later (by omega) ack

/-- An event of a name that is an arrival took it from below. -/
private theorem below_of_arrival {nm : Nat} {x : Tagged Msg} {r : Rx} {m : RecvMore} (is : x.ev = .entry (.received r m))
    (paired : x.pair ≠ none) : ∀ {log : List (CallsEv Msg)}, .conn nm x ∈ toHostLog log → log.flatMap CallsEv.below ≠ []
  | e :: log, inside => by
    rw [List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and_or]
    by_cases there : .conn nm x ∈ toHostLog log
    · exact .inr (below_of_arrival is paired there)
    · refine .inl ?_
      obtain ⟨pair, opens, ev⟩ := x
      obtain ⟨p, rfl⟩ := Option.ne_none_iff_exists'.mp paired
      obtain rfl := is
      cases e with
      | host e =>
        obtain rfl := (List.mem_cons.mp inside).resolve_right there
        simp [CallsEv.below, HostEv.below, Tagged.below, TcpProtoSpec.Ev.below]
      | connRstOwe => simp [CallsEv.below]
      | unsentSeg _ _ _ _ _ lost => cases lost <;> simp_all [toHostLog]
      | _ => simp_all [toHostLog]

/-- The program asks for something of a connection, or opens one. -/
def Asks (P : UserAsk → Prop) : Above → Prop
  | .opens _ ask | .call _ ask => P ask

/-- The call opens a connection, or gives or takes octets. -/
private def Works : TcpProtoSpec.UserCall → Prop
  | .openActive .. | .openPassive .. | .send .. | .receive _ => True
  | _ => False

/-- Such a call on the log of a name was asked from above. -/
private theorem asked_of_call {nm : Nat} {x : Tagged Msg} {t : Nat} {call : TcpProtoSpec.UserCall} (is : x.ev = .entry (.user t call))
    (works : Works call) : ∀ {log : List (CallsEv Msg)}, .conn nm x ∈ toHostLog log →
      ∃ w ∈ log.flatMap CallsEv.above, Asks (· = call.toAsk) w
  | e :: log, inside => by
    by_cases there : .conn nm x ∈ toHostLog log
    · obtain ⟨w, member, asks⟩ := asked_of_call is works there
      exact ⟨w, by rw [List.flatMap_cons]; exact List.mem_append_right _ member, asks⟩
    · obtain ⟨pair, opens, ev⟩ := x
      obtain rfl := is
      cases e with
      | host e =>
        obtain rfl := (List.mem_cons.mp inside).resolve_right there
        cases opens <;> exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), rfl⟩
      | unsentSeg _ _ _ _ _ lost => cases lost <;> simp_all [toHostLog]
      | release _ _ starts => cases call <;> first | exact works.elim | (cases starts <;> simp_all [toHostLog])
      | _ => simp_all [toHostLog, Works]

variable {es : List TcpSettleEv} {done xs : List LayerEvSettle}

local notation "settleForm" =>
  formWithSettle fun settled => formWithResolution Msg cfgOf secret tolPpm cfg cookies settled

/-- The call opens no connection. -/
def OpensNone : TcpHostCall → Prop
  | .OpenActive .. | .OpenPassive .. => False
  | _ => True

private theorem setting_opens_none {setting : fictionet_interface_streams.tcp.TcpSetting} {t : Nat} {call : TcpProtoSpec.UserCall}
    (is : tcpSettingAsk setting = call.toAsk) : (Entry.user t call : Entry Msg).openCall = false := by
  unfold tcpSettingAsk at is
  repeat' split at is
  all_goals cases call <;> first | rfl | cases is

/-- **In a call in which only calls and answers cross, without an OPEN, no event of a name is an arrival or an OPEN.** -/
theorem still_in_call (reads : HostReads cfgOf secret tolPpm cfg (before ++ toHostLog (project es)) cs cookies)
    (below : (project es).flatMap CallsEv.below = [])
    (above : es.flatMap (settleForm).above = tookAbove tcpReadingWithSettle done xs)
    (noOpen : ∀ q, .above (.call (.inl q)) ∈ xs → OpensNone q.1) (nm : Nat) :
    ∀ e ∈ (subLog nm (toHostLog (project es))).map Tagged.ev, Still e := by
  intro e event
  obtain ⟨x, here, rfl⟩ := List.mem_map.mp event
  have noArrival {y : Tagged Msg} (inside : .conn nm y ∈ toHostLog (project es)) (r : Rx) (m : RecvMore) :
      y.ev ≠ .entry (.received r m) := fun is => by
    refine below_of_arrival is (fun none_ => ?_) inside below
    have there : y ∈ subLog nm (before ++ toHostLog (project es)) := by
      rw [Uniq.subLog_append]; exact List.mem_append_right _ (TcpLayerCookie.mem_subLog_of_conn_mem' inside)
    obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp there
    obtain ⟨c, -, -, paired, -⟩ := (reads.1 nm (mem_names_of_conn_mem (List.mem_append_right _ inside))).2.2.2.2.2.2.2.1 k y at_
    cases none_.symm.trans (paired (by rw [is]; rfl))
  have inside := TcpLayerCookie.conn_mem_of_mem_subLog here
  refine ⟨?_, ?_, noArrival inside⟩
  · by_contra opened
    obtain ⟨t, call, is, opens⟩ : ∃ t call, x.ev = .entry (.user t call) ∧ (Entry.user t call : Entry Msg).openCall = true := by
      unfold TcpProtoSpec.Ev.isOpen at opened
      split at opened
      · exact ⟨_, _, by assumption, rfl⟩
      · exact ⟨_, _, by assumption, rfl⟩
      · exact (opened rfl).elim
    obtain ⟨w, asked, asks⟩ := asked_of_call is (by cases call <;> trivial) inside
    obtain ⟨⟨q, data⟩, crossed, rfl⟩ | rfl := crossed_of_above above asked
    · have none_ := noOpen _ crossed
      cases q with
      | OpenActive | OpenPassive => exact none_
      | Set => exact Bool.noConfusion ((setting_opens_none asks).symm.trans opens)
      | _ => cases call <;> simp_all [Asks, tcpReading, UserCall.toAsk, Entry.openCall]
    · cases call <;> simp_all [Asks, UserCall.toAsk, Entry.openCall]
  · by_contra rebuilt
    obtain ⟨y, r, m, inside, is⟩ := ack_of_rebuilt reads inside (Bool.eq_true_of_not_eq_false rebuilt)
    exact noArrival inside r m is

/-- A call without a SEND or a RECEIVE leaves no octets on the log. -/
theorem no_octets (above : es.flatMap (settleForm).above = tookAbove tcpReadingWithSettle done xs)
    (none_ : ∀ q, .above (.call (.inl q)) ∉ xs) (nm : Nat) :
    sendsOf (subLog nm (toHostLog (project es))) = [] ∧ takesOf (subLog nm (toHostLog (project es))) = [] := by
  have silent {x : Tagged Msg} {t : Nat} {call : TcpProtoSpec.UserCall} (here : x ∈ subLog nm (toHostLog (project es)))
      (is : x.ev = .entry (.user t call)) : ¬ Works call := fun works => by
    obtain ⟨w, asked, asks⟩ := asked_of_call is works (TcpLayerCookie.conn_mem_of_mem_subLog here)
    obtain ⟨q, crossed, -⟩ | rfl := crossed_of_above above asked
    · exact none_ q crossed
    · cases call <;> simp_all [Asks, Works, UserCall.toAsk]
  constructor <;> refine List.filterMap_eq_nil_iff.mpr fun x here => ?_ <;> split <;> first | rfl | (rename_i is; exact (silent here is trivial).elim)

#print axioms still_in_call
#print axioms no_octets

end TcpTop
