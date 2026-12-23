import RfcFormTcpAborted
import TcpLayer.Lemmas.ReceiveGives.Again
import TcpLayer.Lemmas.ReceiveGives.Next

/-! # What a connection has left to give, later

`rest_later`: what the last log of a record has left to give is, in a reading of a longer log of the record, a prefix
of what RECEIVE gave since and what the last log has left then. When the last log is another one, the record went back
to LISTEN in between, and nothing was left (`octets_of_again`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpProtoSpec.HostCalls.Uniq TcpLayerRowAsLog

set_option autoImplicit false

namespace TcpLayerReceiveGives

variable {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl₁ tl₂ : List (Tagged M)} {xs ys : List (Inc M)}
  {s₁ s₂ : Inc M → Nat → List (Option Bool)} {h₁ h₂ : Inc M → Bool} {c : Inc M}

theorem rest_later (one : RecReads cfgOf secret tolPpm cfg tl₁ xs s₁ h₁)
    (two : RecReads cfgOf secret tolPpm cfg (tl₁ ++ tl₂) ys s₂ h₂)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs)
    (openFirst : OpenFirst (tl₁ ++ tl₂)) (passiveFirst : PassiveFirst (tl₁ ++ tl₂)) (stays : Stays (tl₁ ++ tl₂))
    (last : xs.getLast? = some c) (some_ : pevs c ≠ []) (syns : SynsWsConsistent c.proto)
    {now : Inc M} (lastY : ys.getLast? = some now) (notFresh : ∀ k, ys[k + 1]? = some now → now.start ≠ .fresh) :
    rest c.agreed (entries c.log) <+:
      (receivedStream (entries (tl₂.map Tagged.ev))).map some ++ rest now.agreed (entries now.log) := by
  obtain ⟨y, p, ext, mine, later, atY, start, rel, eq, own, noExt, from_, isLater, split, events, given, cleanY⟩ :=
    cut one two cleanReopen cleanListen last some_
  have insideX : 0 < xs.length := List.length_pos_of_mem (List.mem_of_getLast? last)
  have insideY := (List.getElem?_eq_some_iff.mp atY).1
  have atNow : ys[ys.length - 1]? = some now := by rwa [← List.getLast?_eq_getElem?]
  by_cases same : ys.length = xs.length
  · rw [same, atY] at atNow
    obtain rfl := Option.some.inj atNow
    rw [isLater, List.drop_eq_nil_of_le (by omega), List.map_nil, List.flatten_nil, List.append_nil] at split
    have insideNow := List.mem_of_getElem? atY
    obtain ⟨_, _, _, traceY⟩ := two.2.2.2.2.2.2.2.2 y insideNow
    have parts : entries y.log = (entries y.carried ++ entries mine) ++ entries (tl₂.map Tagged.ev) := by
      unfold Conn.log
      rw [split, entries_append, entries_append, List.append_assoc]
    have protoY := proto_eq_carried_append_pevs y
    have events' : proj (entries y.carried ++ entries mine) = p := by
      rw [eq, own, ← List.append_assoc] at protoY
      rw [proj_append, events]
      exact (List.append_cancel_right protoY).symm
    have noOctets : receivedStream (entries y.carried) = [] := by
      have all := (receives_past_front two atY cleanY (List.nil_append _).symm rfl).1
      unfold Conn.log at all
      rw [entries_append, receivedStream_append] at all
      have := congrArg List.length all
      rw [List.length_append] at this
      exact List.length_eq_zero_iff.mp (by omega)
    have given' : receivedStream (entries y.carried ++ entries mine) = receivedStream (entries c.log) := by
      rw [receivedStream_append, noOctets, List.nil_append, given]
    rw [← rest_at_cut one two (List.mem_of_getLast? last) insideNow rel eq syns events' given', parts]
    have ok := traceY.receive_data
    rw [parts] at ok
    exact rest_grows ok
  · -- The record went on with another log. It did not start afresh, for then so would the last one.
    have atNext : ys[xs.length - 1 + 1]? = some ys[xs.length - 1 + 1] := List.getElem?_eq_getElem (by omega)
    generalize ys[xs.length - 1 + 1] = w at atNext
    have again : w.start ≠ .fresh := fun freshW => by
      refine notFresh (ys.length - 2) (by rw [show ys.length - 2 + 1 = ys.length - 1 by omega]; exact atNow) ?_
      exact fresh_later two openFirst passiveFirst atNext freshW (ys.length - 1 - (xs.length - 1 + 1)) now
        (by rw [show xs.length - 1 + 1 + (ys.length - 1 - (xs.length - 1 + 1)) = ys.length - 1 by omega]; exact atNow)
    have none_ := octets_of_again two stays atY atNext
      (by rw [own]; exact fun h => some_ (List.append_eq_nil_iff.mp h).1) again
    have noneC : peerOctets c.agreed c.proto = [] := by
      have grown := peerOctets_append y.agreed p ext
      rw [← eq, none_, octets_at_cut one two (List.mem_of_getLast? last) (List.mem_of_getElem? atY) rel eq syns] at grown
      exact List.prefix_nil.mp grown
    unfold rest
    rw [show proj (entries c.log) = c.proto from rfl, noneC, List.drop_nil]
    exact List.nil_prefix

end TcpLayerReceiveGives
