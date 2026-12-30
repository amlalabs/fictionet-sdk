import TcpLayer.Top.Calls.HeardOnRecord
import TcpLayer.Top.Calls.DialNow
import TcpLayer.Lemmas.Calls.ConnectionOfRecord

/-! # What the connection of an active OPEN hears comes from its remote socket

A segment on the record of an active OPEN is for the two sockets that the OPEN named. So the record heard no more than the segments
between them, and the hard ICMP errors, that TCP took from IP (`heard_le_came`). -/

open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerTopInv TcpLayerTopJoin
open Aeneas.Std (U8 U32)
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

/-- IP handed TCP a segment for the connection between the two sockets, with octets that are as `K` says, or a hard ICMP error. -/
def CameFor {Message : Type} (pair : Lookup.Pair Address) (b : CallsBelow Message) (K : Bytes → Prop := fun _ => True) : Prop :=
  match b with
  | .host (.segment src dst s) => arrivedFor src dst s.bytes = pair ∧ K s.bytes
  | .icmp e => e.hard = true
  | _ => False

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Aeneas.Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow}
  {old new log : List TcpSettleEv} {h : List LayerEvSettle}

/-- The header of a segment that a connection took is the one its octets have. -/
theorem received_header (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {nm : Nat} {x : Tagged Msg}
    (member : x ∈ subLog nm (toHostLog (project log))) {r : Rx} {m : RecvMore} (ev : x.ev = .entry (.received r m)) :
    r.seg.header = parseHeader r.bytes := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨cs, reads, -⟩ := base.witness
  have record := reads.1 nm (mem_names_of_conn_mem (mem_subLog member))
  obtain ⟨k, place⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨c, inc, -⟩ := record.tagAt place
  have there : x.ev ∈ c.own := own_of_incAt (by rw [← record.ownEvents, List.getElem?_map, place]; rfl) inc
  obtain ⟨_, -, -, trace⟩ := record.2.2.2.2.2.2.2.2 c (incAt_mem _ _ _ inc)
  have logged : Event.received r ∈ c.proto := List.mem_filterMap.mpr
    ⟨.received r m, mem_entries (.inl rfl) (List.mem_append_right _ (ev ▸ there)), rfl⟩
  obtain ⟨_, before⟩ := ResetProgress.withPrefixAux_mem [] _ _ logged
  exact (trace.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 _ before).recv_ok.1.2.2.2.2.2.1

open Classical in
/-- **The connection of an active OPEN heard no more in `new`** than the segments of its remote socket and the hard errors in it. -/
theorem heard_le_came (rel : TcpRel mem laws config key cookieKey deviceMtu s (old ++ new) h) {nm t : Nat}
    {pair : Option (Lookup.Pair Address)} {here : Address} {port : UInt16} {remote : Lookup.Socket Address} {b : Bool}
    {route : Option (List Nat)} {K : Bytes → Prop} [DecidablePred K]
    (opened : .conn nm ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩ ∈
      toHostLog (project (old ++ new))) :
    (subLog nm (toHostLog (project new))).countP (Heard ·.ev K) ≤
      ((project new).flatMap CallsEv.below).countP (CameFor ⟨⟨here, port⟩, remote⟩ · K) := by
  have ⟨_, _, base, _⟩ := rel
  obtain ⟨cs, reads, rows, -⟩ := base.witness
  refine heard_le fun x inside heard => ?_
  have member : x ∈ subLog nm (toHostLog (project (old ++ new))) := by
    rw [TcpLayerTopJoin.project_append, TcpLayerTopJoin.subLog_hostLog_append]
    exact List.mem_append_right _ inside
  have named := mem_names_of_conn_mem (mem_subLog member)
  have record := reads.1 nm named
  obtain ⟨k, place⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨c, inc, own, addressed, ends, -⟩ := record.tagAt place
  have there : x.ev ∈ c.own := own_of_incAt (by rw [← record.ownEvents, List.getElem?_map, place]; rfl) inc
  have logs := log_of_active reads (base.opened.first nm) (rows.rows.listen_start_clean nm named)
    (TcpLayerCookie.mem_subLog_of_conn_mem' opened)
  -- What a record holds a pair for has an OPEN, so it is of the two sockets.
  have held {pre : List (HostEv Msg)} {p} (holds : (recordAt cs pre nm).tcbs = [p]) : p = ⟨⟨here, port⟩, remote⟩ := by
    obtain ⟨d, log, now, -, rfl, begun⟩ :=
      TcpLayerCalls.connection_of_pair (show p ∈ (recordAt cs pre nm).tcbs by rw [holds]; exact List.mem_singleton_self p)
    obtain ⟨among, prefix_⟩ := current_mem _ _ _ _ now
    refine (logs d among).resolve_right fun ⟨quiet, unopened⟩ =>
      quiet_log (c := { d with carried := [], own := log }) (fun e inside => quiet e ?_) ?_ begun
    · obtain ⟨rest, whole⟩ := prefix_
      change e ∈ proj (entries d.log)
      rw [← whole, Uniq.entries_append, proj_append]
      exact List.mem_append_left _ inside
    · obtain ⟨rest, whole⟩ := prefix_
      rw [← whole, Uniq.entries_append, List.any_append, Bool.or_eq_false_iff] at unopened
      exact unopened.1
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp (mem_subLog member)
  have rule := reads.2.1 i _ at_
  obtain ⟨_, _, ev⟩ := x
  cases ev with
  | rebuilt => exact heard.elim
  | entry e =>
    cases e with
    | icmp => exact ⟨_, List.mem_singleton_self _, heard⟩
    | received r m =>
      obtain rfl : _ = some c.pair := addressed rfl
      obtain ⟨here_, there_, -⟩ := ends _ _ _ rfl
      have logged : Event.received r ∈ c.proto := List.mem_filterMap.mpr
        ⟨.received r m, mem_entries (.inl rfl) (List.mem_append_right _ there), rfl⟩
      have header := received_header rel member rfl
      have is := (logs c (incAt_mem _ _ _ inc)).resolve_right fun quiet => quiet.1 _ logged (.inr ⟨r, rfl⟩)
      refine ⟨_, List.mem_singleton_self _, ?_, heard⟩
      change arrivedFor c.pair.remoteSocket.address c.pair.localSocket.address r.bytes = _
      rw [← is]; unfold arrivedFor; rw [← header, here_, there_]
    | _ => exact heard.elim
  | _ =>
    obtain rfl : _ = some c.pair := addressed rfl
    obtain ⟨here_, there_, -⟩ := ends _ _ _ rfl
    have is := held rule
    refine ⟨_, List.mem_singleton_self _, ?_, heard⟩
    rw [← is]; unfold arrivedFor; rw [here_, there_]

end TcpTop
