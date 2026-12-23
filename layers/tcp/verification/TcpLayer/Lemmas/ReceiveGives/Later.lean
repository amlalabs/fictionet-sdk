import RfcFormTcpHeldSettings
import TcpLayer.Lemmas.ReceiveGives.Next

/-! # What a connection has left to give, later

`rest_later`: while no event puts the connection back in LISTEN or opens it again (`startsAgain`), the last log of
a longer reading is the same connection, and what was left to give is a prefix of what RECEIVE gave since and what
is left now. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpProtoSpec.HostCalls.Uniq TcpLayerRowAsLog

set_option autoImplicit false

namespace TcpLayerReceiveGives

/-- The event ends a connection whose record goes on with another: back in LISTEN (RFC 9293 3.10.7.4, 3.5.3), or
opened again from TIME-WAIT (RFC 9293 3.6.1, RFC 6191). -/
def startsAgain : Event → Bool
  | .received x => x.d.action == .toListen || x.d.action == .reopen
  | .closed _ .toListenTimeout => true
  | .closed _ (.hardIcmp passive) => passive
  | _ => false

theorem nextStart_fresh {M : Type} {z : Conn M} {e : Event} (last : z.proto.getLast? = some e) (not_ : startsAgain e = false) :
    nextStart z = .fresh := by
  unfold nextStart
  rw [last]
  cases e with
  | received x =>
    simp only [startsAgain, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at not_
    simp only [not_.1, not_.2, ite_false]
  | closed t why => cases why <;> simp_all [startsAgain]
  | _ => rfl

variable {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl₁ tl₂ : List (Tagged M)} {xs ys : List (Inc M)}
  {s₁ s₂ : Inc M → Nat → List (Option Bool)} {h₁ h₂ : Inc M → Bool} {c : Inc M}

theorem rest_later (one : RecReads cfgOf secret tolPpm cfg tl₁ xs s₁ h₁)
    (two : RecReads cfgOf secret tolPpm cfg (tl₁ ++ tl₂) ys s₂ h₂)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs) (cleanY' : AllListenStartClean ys)
    (last : xs.getLast? = some c) (some_ : pevs c ≠ []) (syns : SynsWsConsistent c.proto)
    (over : ended c.proto = true → nextStart c.toConn = .fresh) (goesOn : ∀ e ∈ proj (entries (tl₂.map Tagged.ev)), startsAgain e = false)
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
  · exfalso
    -- The log before the last ended, and what ended it starts nothing again.
    have at_ : ys[ys.length - 2]? = some ys[ys.length - 2] := List.getElem?_eq_getElem (by omega)
    generalize ys[ys.length - 2] = v at at_
    have closed := ended_of_lt_pred two.2.1 at_ (by omega)
    have fresh : nextStart v.toConn = .fresh := by
      by_cases first : ys.length - 2 = xs.length - 1
      · rw [first, atY] at at_
        obtain rfl := Option.some.inj at_
        by_cases was : ended c.proto = true
        · rw [noExt was, List.append_nil] at eq
          rw [← eq] at rel
          exact (nextStart_protoRel (b₁? := none) (b₂? := none) start.reopened_iff rel was rfl).symm.trans (over was)
        have someExt : ext ≠ [] := by
          rintro rfl
          rw [eq, List.append_nil, ← ended_protoRel rel] at closed
          exact was closed
        obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp (mt List.getLast?_eq_none_iff.mp someExt)
        exact nextStart_fresh (by rw [eq, List.getLast?_append, he]; rfl) (goesOn e (from_ e (List.mem_of_getLast? he)))
      · have some' := pevs_ne_nil two at_ closed fun h => carried_proj_nil two cleanY' at_ (.inr h)
        obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp (mt List.getLast?_eq_none_iff.mp some')
        refine nextStart_fresh (by rw [proto_eq_carried_append_pevs, List.getLast?_append, he]; rfl) (goesOn e ?_)
        have inLater : e ∈ proj (entries later) := by
          rw [isLater, proj_entries_flatten]
          refine List.mem_flatten.mpr ⟨pevs v, List.mem_map_of_mem ?_, List.mem_of_getLast? he⟩
          refine List.mem_of_getElem? (i := ys.length - 2 - xs.length) ?_
          rw [List.getElem?_drop, show xs.length + (ys.length - 2 - xs.length) = ys.length - 2 by omega]
          exact at_
        rcases List.append_eq_append_iff.mp split with ⟨m, long, rest_⟩ | ⟨m, long, rest_⟩
        · have both : pevs c = pevs y ++ proj (entries m) := by
            rw [← events, long, entries_append, proj_append]; rfl
          rw [own, List.append_assoc] at both
          have none_ := List.append_cancel_left ((List.append_nil _).trans both)
          rw [rest_, entries_append, proj_append, (List.append_eq_nil_iff.mp none_.symm).2, List.nil_append] at inLater
          exact inLater
        · rw [rest_, entries_append, proj_append]
          exact List.mem_append_right _ inLater
    have next : ys[ys.length - 2 + 1]? = some now := by rw [show ys.length - 2 + 1 = ys.length - 1 by omega]; exact atNow
    obtain ⟨b, ⟨-, how, -⟩, -, -⟩ := follows_at none _ _ v now two.2.1 at_ next
    refine notFresh _ next ?_
    rcases how with h | ⟨h, -⟩
    · exact h.trans fresh
    · cases (h : nextStart v.toConn = .listen).symm.trans fresh

end TcpLayerReceiveGives
