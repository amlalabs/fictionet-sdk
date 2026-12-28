import TcpLayer.Lemmas.ReceiveGives.Next

/-! # A RECEIVE before the connection has an event gives nothing

`next_waits`: the last log of a record has no protocol event of its own (LISTEN, or an OPEN whose SYN is not sent),
and a RECEIVE comes after it with none but quiet events between. It gives no octet: a longer reading has it in that log, or at the end of the
one before, which went back to LISTEN (RFC 9293 3.10.3, LISTEN and SYN-SENT: "Queue for processing after entering
ESTABLISHED state"). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpProtoSpec.HostCalls.Uniq TcpLayerRowAsLog
open TcpProtoSpec.Received (next_receive rest)

set_option autoImplicit false

namespace TcpLayerReceiveGives

variable {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl₁ : List (Tagged M)} {xs ys : List (Inc M)}
  {s₁ s₂ : Inc M → Nat → List (Option Bool)} {h₁ h₂ : Inc M → Bool} {c : Inc M}

theorem next_waits (one : RecReads cfgOf secret tolPpm cfg tl₁ xs s₁ h₁)
    {between more : List (Tagged M)} {x : Tagged M}
    (two : RecReads cfgOf secret tolPpm cfg (tl₁ ++ (between ++ x :: more)) ys s₂ h₂)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs) (stays : Stays tl₁)
    (syns : ∀ z ∈ xs, SynsWsConsistent z.proto)
    (last : xs.getLast? = some c) (none_ : pevs c = []) (notFresh : ∀ k, xs[k + 1]? = some c → c.start ≠ .fresh)
    (quiet : Quiet (between.map Tagged.ev)) {t : Nat} {d : Bytes}
    (receive : x.ev = .entry (.user t (.receive d))) : d = [] := by
  have insideX : 0 < xs.length := List.length_pos_of_mem (List.mem_of_getLast? last)
  have atC : xs[xs.length - 1]? = some c := by rwa [← List.getLast?_eq_getElem?]
  have events := two.2.2.2.2.2.1
  rw [List.map_append, List.map_append, List.map_cons, receive, ← List.append_assoc] at events
  obtain ⟨k, z, u, v, atZ, own, front, -⟩ := locate events.symm
  have insideZ := List.mem_of_getElem? atZ
  obtain ⟨noArrival, -⟩ := quiet.reads two fun e member => by
    rw [List.map_append, List.map_append]
    exact List.mem_append_right _ (List.mem_append_left _ member)
  have total : ((xs.take (xs.length - 1)).map pevs).flatten ++ proj (entries (between.map Tagged.ev)) =
      ((ys.take k).map pevs).flatten ++ proj (entries u) := by
    have all := congrArg (fun z => proj (entries z)) front
    rw [one.2.2.2.2.2.1] at all
    simp only [entries_append, proj_append, proj_entries_flatten] at all
    rw [← all]
    congr 1
    conv_rhs => rw [← List.take_append_drop (xs.length - 1) xs, List.drop_eq_getElem_cons (by omega),
      List.drop_eq_nil_of_le (by omega), (List.getElem?_eq_some_iff.mp atC).2]
    simp [none_]
  have fronts := front_events one two cleanReopen cleanListen
  have some_ {k : Nat} {w : Inc M} (at_ : xs[k]? = some w) (later : k + 1 < xs.length) : pevs w ≠ [] :=
    pevs_ne_nil one at_ (ended_of_lt_pred one.2.1 at_ later) fun h => carried_proj_nil one cleanListen at_ (.inr h)
  by_cases before : k < xs.length - 1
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
    have reach := congrArg List.length total
    rw [List.length_append, List.length_append] at reach
    have next : k + 1 = xs.length - 1 := by
      by_contra other
      have atV : xs[k + 1]? = some xs[k + 1] := List.getElem?_eq_getElem (by omega)
      have more := List.length_pos_of_ne_nil (some_ atV (by omega))
      have le := front_le xs (show k + 2 ≤ xs.length - 1 by omega)
      rw [front_succ atV, front_succ atW, fronts k (by omega), ← same] at le
      omega
    rw [← next] at atC
    have quiet_ := octets_of_again one stays atW atC (notFresh k atC)
    rw [← octets_at_cut one two (List.mem_of_getElem? atW) insideZ rel eq (syns _ (List.mem_of_getElem? atW))] at quiet_
    rw [noExt closed, List.append_nil] at eq
    obtain ⟨_, _, _, trace⟩ := two.2.2.2.2.2.2.2.2 z insideZ
    have parts : entries z.log = (entries z.carried ++ entries u) ++ .user t (.receive d) :: entries v := by
      unfold Conn.log; rw [own, entries_append, entries_append, List.append_assoc]; rfl
    have gives := next_receive trace.receive_data parts
    have grown := Received.peerOctets_append z.agreed (proj (entries z.carried ++ entries u))
      (proj (.user t (.receive d) :: entries v))
    rw [← proj_append, ← parts, show proj (entries z.log) = p from eq, quiet_] at grown
    unfold rest at gives
    rw [List.prefix_nil.mp grown, List.drop_nil] at gives
    exact List.map_eq_nil_iff.mp (List.prefix_nil.mp gives)
  · -- The last log, or one after it: no arrival came since.
    obtain ⟨tail, is⟩ := List.take_prefix_take_left (l := ys) (show xs.length - 1 ≤ k by omega)
    rw [← is, List.map_append, List.flatten_append, ← fronts _ (by omega), List.append_assoc] at total
    refine no_octets_at_start two atZ own fun r member => noArrival r ?_
    rw [List.append_cancel_left total]
    exact List.mem_append_right _ member

end TcpLayerReceiveGives
