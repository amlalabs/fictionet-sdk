import TcpLayer.Lemmas.ReceiveGives.Again
import TcpLayer.Lemmas.ReceiveGives.Next

/-! # A RECEIVE before the connection has an event gives nothing

`next_waits`: the last log of a record has no protocol event of its own (LISTEN, or an OPEN whose SYN is not sent),
and the first event after is a RECEIVE. It gives no octet: a longer reading has it in that log, or at the end of the
one before, which went back to LISTEN (RFC 9293 3.10.3, LISTEN and SYN-SENT: "Queue for processing after entering
ESTABLISHED state"). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpProtoSpec.HostCalls.Uniq TcpLayerRowAsLog

set_option autoImplicit false

namespace TcpLayerReceiveGives

variable {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl₁ : List (Tagged M)} {xs ys : List (Inc M)}
  {s₁ s₂ : Inc M → Nat → List (Option Bool)} {h₁ h₂ : Inc M → Bool} {c : Inc M}

private theorem front_le (zs : List (Inc M)) {j k : Nat} (le : j ≤ k) :
    ((zs.take j).map pevs).flatten.length ≤ ((zs.take k).map pevs).flatten.length := by
  obtain ⟨more, is⟩ := List.take_prefix_take_left (l := zs) le
  rw [← is, List.map_append, List.flatten_append, List.length_append]
  omega

private theorem front_succ {zs : List (Inc M)} {k : Nat} {z : Inc M} (at_ : zs[k]? = some z) :
    ((zs.take (k + 1)).map pevs).flatten.length = ((zs.take k).map pevs).flatten.length + (pevs z).length := by
  rw [List.take_add_one, at_]; simp

theorem next_waits (one : RecReads cfgOf secret tolPpm cfg tl₁ xs s₁ h₁) {x : Tagged M} {more : List (Tagged M)}
    (two : RecReads cfgOf secret tolPpm cfg (tl₁ ++ x :: more) ys s₂ h₂)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs) (stays : Stays tl₁)
    (syns : ∀ z ∈ xs, SynsWsConsistent z.proto)
    (last : xs.getLast? = some c) (none_ : pevs c = []) (notFresh : ∀ k, xs[k + 1]? = some c → c.start ≠ .fresh)
    {t : Nat} {d : Bytes} (receive : x.ev = .entry (.user t (.receive d))) : d = [] := by
  have insideX : 0 < xs.length := List.length_pos_of_mem (List.mem_of_getLast? last)
  have atC : xs[xs.length - 1]? = some c := by rwa [← List.getLast?_eq_getElem?]
  have events := two.2.2.2.2.2.1
  rw [List.map_append, List.map_cons, receive] at events
  obtain ⟨k, z, u, v, atZ, own, front, -⟩ := locate events.symm
  have insideZ := List.mem_of_getElem? atZ
  obtain ⟨_, _, _, trace⟩ := two.2.2.2.2.2.2.2.2 z insideZ
  -- It is enough that the peer's stream is empty where the RECEIVE stands.
  suffices empty : peerOctets z.agreed (proj (entries z.carried ++ entries u)) = [] by
    have next := next_receive trace.receive_data (before := entries z.carried ++ entries u) (after := entries v)
      (by unfold Conn.log; rw [own, entries_append, entries_append, List.append_assoc]; rfl)
    unfold rest at next
    rw [empty, List.drop_nil] at next
    exact List.map_eq_nil_iff.mp (List.prefix_nil.mp next)
  have total : ((xs.take (xs.length - 1)).map pevs).flatten.length =
      ((ys.take k).map pevs).flatten.length + (proj (entries u)).length := by
    have all := one.2.2.2.2.2.1
    rw [front] at all
    have all := congrArg (fun z => (proj (entries z)).length) all
    simp only [entries_append, proj_append, List.length_append, proj_entries_flatten] at all
    have whole := front_succ atC
    rw [show xs.length - 1 + 1 = xs.length by omega, List.take_length, none_] at whole
    simp only [List.length_nil, Nat.add_zero] at whole
    exact whole.symm.trans all.symm
  have fronts := front_events one two cleanReopen cleanListen
  have insideK := (List.getElem?_eq_some_iff.mp atZ).1
  have some_ {k : Nat} {w : Inc M} (at_ : xs[k]? = some w) (later : k + 1 < xs.length) : pevs w ≠ [] :=
    pevs_ne_nil one at_ (ended_of_lt_pred one.2.1 at_ later) fun h => carried_proj_nil one cleanListen at_ (.inr h)
  rcases Nat.lt_trichotomy k (xs.length - 1) with before | same | after
  · -- The log before the last one, which went back to LISTEN.
    have atW : xs[k]? = some xs[k] := List.getElem?_eq_getElem (by omega)
    have closed := ended_of_lt_pred one.2.1 atW (by omega)
    obtain ⟨y, p, ext, atY, start, rel, eq, same, noExt, -⟩ :=
      align_longer one two cleanReopen cleanListen atW (proto_ne_nil_of_ended closed)
    rw [atZ] at atY
    obtain rfl := Option.some.inj atY
    rw [noExt closed, List.append_nil] at same
    have part : (proj (entries u)).length ≤ (pevs z).length := by
      unfold pevs
      rw [own, entries_append, proj_append, List.length_append]
      omega
    have next : k + 1 = xs.length - 1 := by
      by_contra other
      have atV : xs[k + 1]? = some xs[k + 1] := List.getElem?_eq_getElem (by omega)
      have more := List.length_pos_of_ne_nil (some_ atV (by omega))
      have le := front_le xs (show k + 2 ≤ xs.length - 1 by omega)
      rw [front_succ atV, front_succ atW, fronts k (by omega), ← same] at le
      omega
    rw [← next] at atC
    have quiet := octets_of_again one stays atW atC (some_ atW (by omega)) (notFresh k atC)
    rw [← octets_at_cut one two (List.mem_of_getElem? atW) insideZ rel eq (syns _ (List.mem_of_getElem? atW))] at quiet
    rw [noExt closed, List.append_nil] at eq
    have grown := peerOctets_append z.agreed (proj (entries z.carried ++ entries u))
      (proj (.user t (.receive d) :: entries v))
    rw [← proj_append, show (entries z.carried ++ entries u) ++ .user t (.receive d) :: entries v = entries z.log by
      unfold Conn.log; rw [own, entries_append, entries_append, List.append_assoc]; rfl] at grown
    rw [show proj (entries z.log) = p from eq, quiet] at grown
    exact List.prefix_nil.mp grown
  · -- The last log: it has no event yet but, at most, the one it starts with.
    rw [same, fronts _ (by omega)] at total
    have quiet : proj (entries u) = [] := List.length_eq_zero_iff.mp (by omega)
    obtain ⟨first, -⟩ := carried_first two atZ (listen_clean one two cleanReopen cleanListen (by omega) atZ)
    rw [proj_append, quiet, List.append_nil]
    exact List.eq_nil_of_length_eq_zero
      ((TcpLayerTopDataProcRfc.peerOctets_length_eq_rcvdData _ _).trans (rcvdData_first _ first))
  · -- A log after that one: the one in between would have an event.
    exfalso
    have atY : ys[xs.length - 1]? = some ys[xs.length - 1] := List.getElem?_eq_getElem (by omega)
    have some' := pevs_ne_nil two atY (ended_of_lt_pred two.2.1 atY (by omega))
      (listen_clean one two cleanReopen cleanListen (by omega) atY)
    have more := List.length_pos_of_ne_nil some'
    have le := front_le ys (show xs.length - 1 + 1 ≤ k by omega)
    rw [front_succ atY, ← fronts _ (by omega)] at le
    omega

end TcpLayerReceiveGives
