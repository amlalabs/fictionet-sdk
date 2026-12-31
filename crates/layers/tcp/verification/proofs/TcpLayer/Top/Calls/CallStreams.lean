import TcpLayer.Lemmas.ReceiveGives.LogOfCall
import TcpLayer.Top.Calls.DialLog
import TcpLayer.Top.Calls.OnlyCalls

/-! # The streams of a connection's log over one call

Two halves. When a call adds SENDs or RECEIVEs, and nothing else crosses TCP, the log of the connection that the name had then grows by
their octets, and no other log of the name does (`streams_of_call`). When none of them has an octet on the name, no log of it grows by
one (`sent_without`, `received_without`), whatever else crosses. -/

open fictionet_interface_streams.tcp (TcpHostCall)
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopJoin TcpLayerReceiveGives

set_option autoImplicit false

namespace TcpTop

local notation "Msg" => fictionet_interface_datagrams.IcmpMessage

/-- The RECEIVEs in the entries of some events, none of them rebuilt from a cookie. -/
theorem receivedStream_events {Message : Type} : ∀ (record : List (Tagged Message)),
    (∀ t call, .rebuilt (.user t call) ∉ record.map Tagged.ev) →
    receivedStream (entries (record.map Tagged.ev)) = (takesOf record).flatten
  | [], _ => rfl
  | x :: rest, whole => by
    have ih := receivedStream_events rest fun t call here => whole t call (List.mem_cons_of_mem _ here)
    obtain ⟨_, _, ev⟩ := x
    unfold receivedStream takesOf at ih ⊢
    cases ev with
    | entry e =>
      cases e with
      | user t call => cases call <;> simpa [entries] using ih
      | _ => exact ih
    | dropped | reset => exact ih
    | rebuilt e =>
      cases e with
      | user t call => exact (whole t call List.mem_cons_self).elim
      | _ => exact ih

variable {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
  {cookies : Option Cookie.Tag} {sackRuns : Nat → Nat}
  {cs cs' : Nat → List (Inc Msg)} {before after : List (HostEv Msg)} {nm : Nat}
  {l es : List TcpSettleEv} {done xs : List LayerEvSettle} {k : Nat} {z : Inc Msg}

local notation "settleForm" =>
  formWithSettle fun l => formWithResolution Msg cfgOf secret tolPpm cfg sackRuns cookies (SettledBefore l)

variable (reads : HostReads cfgOf secret tolPpm cfg (before ++ toHostLog (project es) ++ after) cs cookies)
  (named : nm ∈ names (before ++ toHostLog (project es) ++ after)) (at_ : (cs nm)[k]? = some z)
include reads named at_

omit named at_ in
/-- The octets of the events that a call added to a name. -/
theorem streams_added :
    sendStream (entries ((subLog nm (toHostLog (project es))).map Tagged.ev)) = (sendsOf (subLog nm (toHostLog (project es)))).flatten ∧
      receivedStream (entries ((subLog nm (toHostLog (project es))).map Tagged.ev)) =
        (takesOf (subLog nm (toHostLog (project es)))).flatten := by
  have whole : ∀ t call, .rebuilt (.user t call) ∉ (subLog nm (toHostLog (project es))).map Tagged.ev := fun t call rebuilt => by
    obtain ⟨x, here, is⟩ := List.mem_map.mp rebuilt
    have inside := List.mem_append_left after (List.mem_append_right before (TcpLayerCookie.conn_mem_of_mem_subLog here))
    have record := reads.1 nm (mem_names_of_conn_mem inside)
    have event := List.mem_map_of_mem (f := Tagged.ev) (TcpLayerCookie.mem_subLog_of_conn_mem' inside)
    rw [record.2.2.2.2.2.1, is] at event
    obtain ⟨_, inside, member⟩ := List.mem_flatten.mp event
    obtain ⟨y, there, rfl⟩ := List.mem_map.mp inside
    obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp there
    exact Uniq.rebuilt_call_not_mem record at_ (List.mem_append_right _ member)
  exact ⟨sendStream_events _ whole, receivedStream_events _ whole⟩

omit reads named at_ in
private theorem events_split : (subLog nm (before ++ toHostLog (project es) ++ after)).map Tagged.ev =
    (subLog nm before).map Tagged.ev ++ ((subLog nm (toHostLog (project es))).map Tagged.ev ++ (subLog nm after).map Tagged.ev) := by
  rw [Uniq.subLog_append, Uniq.subLog_append, List.map_append, List.map_append, List.append_assoc]

omit reads named at_ in
private theorem count_split : (subLog nm (before ++ toHostLog (project es))).length =
    ((subLog nm before).map Tagged.ev).length + ((subLog nm (toHostLog (project es))).map Tagged.ev).length := by
  simp [Uniq.subLog_append]

/-- Without a SEND of octets on the name none of its logs has more octets sent. -/
theorem sent_without (none_ : (sendsOf (subLog nm (toHostLog (project es)))).flatten = []) :
    sendStream (logTo (cs nm) k z (subLog nm (before ++ toHostLog (project es))).length) =
      sendStream (logTo (cs nm) k z (subLog nm before).length) := by
  simpa only [count_split, List.length_map] using (log_without reads named at_ events_split).1
    ((streams_added reads).1.trans none_)

/-- Without a RECEIVE of octets on the name none of its logs has more octets received. -/
theorem received_without (none_ : (takesOf (subLog nm (toHostLog (project es)))).flatten = []) :
    receivedStream (logTo (cs nm) k z (subLog nm (before ++ toHostLog (project es))).length) =
      receivedStream (logTo (cs nm) k z (subLog nm before).length) := by
  simpa only [count_split, List.length_map] using (log_without reads named at_ events_split).2
    ((streams_added reads).2.trans none_)

open Classical in
/-- **The octets of the SENDs and RECEIVEs of one call are on the log of the connection that was in place before it.** `now` is a reading
of the record right after the call, with the memory that the connections had then. -/
theorem streams_of_call {then_ : Secret → NamedConfig} (now : HostReads then_ secret tolPpm cfg (before ++ toHostLog (project es)) cs' cookies)
    (answered : CallsAnswered xs) (below : (project es).flatMap CallsEv.below = [])
    (above : es.flatMap (settleForm).above = tookAbove tcpReadingWithSettle done xs)
    (up : List.Forall₂ tcpReadingWithSettle.up (ups xs) (es.flatMap (settleForm).up))
    (noOpen : ∀ q, .above (.call (.inl q)) ∈ xs → OpensNone q.1) :
    sendStream (logTo (cs nm) k z (subLog nm (before ++ toHostLog (project es))).length) =
        sendStream (logTo (cs nm) k z (subLog nm before).length) ++
          (if InPlace (cs nm) k z (subLog nm before).length then ((callsIn xs).flatMap fun c => sentBy nm (.inl c.1, .inl c.2)).flatten
            else []) ∧
      receivedStream (logTo (cs nm) k z (subLog nm (before ++ toHostLog (project es))).length) =
        receivedStream (logTo (cs nm) k z (subLog nm before).length) ++
          (if InPlace (cs nm) k z (subLog nm before).length then ((callsIn xs).flatMap (octetsTaken nm)).flatten else []) := by
  have still := still_in_call (sackRuns := sackRuns) now below above noOpen nm
  obtain ⟨sent, taken⟩ := octets_in_order answered above up nm
  rw [← sent, ← taken, ← (streams_added reads).1, ← (streams_added reads).2]
  split
  · next held =>
    simpa only [count_split, List.length_map] using log_of_call reads named at_ events_split still
      (by simpa only [List.length_map] using held)
  · next other =>
    simpa only [count_split, List.length_map, List.append_nil] using log_of_other reads named at_ events_split still
      (by simpa only [List.length_map] using other)

end TcpTop
