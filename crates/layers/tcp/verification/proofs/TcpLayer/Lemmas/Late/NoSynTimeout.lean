import TcpLayer.Lemmas.Handshake.SynSent.Est.ProcRow.OfferWindowRoom
import TcpLayer.Lemmas.Late.RowReading
import TcpLayer.Lemmas.Late.SameRetries
import TcpLayer.Lemmas.Late.YoungWait

/-! # A half-open connection whose wait begins in a call is not given up in it

R2 of a SYN comes more than three minutes after the wait began. An expiry before the call that reached R2 would have closed the
connection before the call (`answered_before`), and one in the call finds a wait that is too short (`no_syn_timeout`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.SendStream
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerLate

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net net₀ : Network} {tolPpm : Nat} {a a₀ : Agreed}
  {tr front front₀ tail es after : List (Entry Msg)} {reopened reopened₀ handed handed₀ cookie cookie₀ : Bool}
  {offer offer₀ : Nat → List (Option Bool)} {t : Nat} {y : UInt32}

private theorem thresholds_timer :
    thresholds tcpEndpointConfig a (tr ++ [.timerExpired t]) y = thresholds tcpEndpointConfig a tr y := by
  have settings : r2Now tcpEndpointConfig (tr ++ [.timerExpired t]) = r2Now tcpEndpointConfig tr :=
    congrArg Settings.r2 (settingsNow_append_noSettings _ _ (by simp [Entry.setting]))
  unfold thresholds
  rw [deferredRtoOrigin_snoc_timer, settings, show proj (tr ++ [.timerExpired t]) = proj tr by simp [proj, Entry.event?]]

/-- While the connection is open no expiry reached R2. -/
theorem answered_before
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig a tr reopened offer handed cookie)
    (live : ended (proj tr) = false) (pending : NoPendingR2Timeout tcpEndpointConfig a tr) {u w : List (Entry Msg)}
    (split : tr = u ++ .timerExpired t :: w) (waits : earliestRtoPosition a u = some y) {n ms : Nat}
    (limit : (thresholds tcpEndpointConfig a u y).2 = some (.timeoutsAndElapsed n ms))
    (hit : reached a (u ++ [.timerExpired t]) y t (.timeoutsAndElapsed n ms) = true) : probesAnswered a (proj u) = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨-, stops, -⟩, -⟩ := trace
  by_contra silent
  have silent := Bool.eq_false_iff.mpr silent
  have at_ : tr[u.length]? = some (.timerExpired t) := by simp [split]
  have before : tr.take u.length = u := by simp [split]
  rw [← before] at waits limit hit silent
  have more := pending.1 u.length t at_ y waits _ limit hit silent
  obtain ⟨k, _, -, over | ⟨-, over⟩⟩ := stops u.length t at_ more y waits _ limit hit silent <;>
    exact Bool.false_ne_true (live.symm.trans (TcpLayerTopHandshakeSynSentEstProcRow.ended_of_closed (List.mem_of_getElem? over)))

/-- **The listener does not take back a connection whose wait began in this call.** Before the call its log ended in `tail`, in
another reading too, and `es` came in the call at `t`. -/
theorem no_syn_timeout
    (trace₀ : EndpointTraceUntimed cfgOf secret net₀ tolPpm tcpEndpointConfig a₀ (front₀ ++ tail) reopened₀ offer₀ handed₀ cookie₀)
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig a
      (front ++ tail ++ es ++ .wire (.closed t .toListenTimeout) :: after) reopened offer handed cookie)
    (live : ended (proj (front₀ ++ tail)) = false) (pending : NoPendingR2Timeout tcpEndpointConfig a₀ (front₀ ++ tail))
    (quiet : Uniq.Front front)
    (along : ∀ n, SameProto a₀ a (proj (front₀ ++ tail.take n)) (proj (front ++ tail.take n)) ∧
      SameView a₀ a (front₀ ++ tail.take n) (front ++ tail.take n))
    (waits : WaitsFrom a₀ (front₀ ++ tail) t) (unsent : ∀ e ∈ es, ∀ x, e.event? ≠ some (.sent x))
    (open_ : ∀ t c, .wire (.closed t c) ∉ es) (now : ∀ e ∈ es, e.time = t)
    (syns : ∀ u, u <+: front ++ tail ++ es → ∀ t seq, (sndState a (proj u)).iss = none → .lowerDeferred t seq false ∉ u) :
    False := by
  obtain ⟨-, times, -, -, -, -, -, -, -, -, -, -, timeouts, -⟩ := id trace
  have events := trace.events_ok
  rw [SendStream.proj_append] at events
  have rule := timeouts (front ++ tail ++ es).length t .toListenTimeout (.inr rfl) (by simp)
  rw [List.take_left] at rule
  simp only [reduceCtorEq, false_and, or_false] at rule
  obtain ⟨j, te, y, r2, response, expired, silent, position, limit, hit, -⟩ := rule
  have less : j < (front ++ tail ++ es).length := by
    unfold inResponse at response
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp response).1
  have early : te ≤ t := times j _ less _ (.wire (.closed t .toListenTimeout)) expired (by simp)
  rw [List.getElem?_append_left less] at expired
  rw [List.take_append_of_le_length less] at silent position limit hit
  obtain ⟨-, -, -, -, -, -, (half : relistens a (proj (front ++ tail ++ es)) = true)⟩ := events _ (Uniq.mem_withPrefix_split _ _ _)
  have young : (sndState a (proj (front ++ tail ++ es))).synAcked = false := by
    simp only [relistens, phase, established, Bool.and_eq_true, beq_iff_eq] at half
    grind
  have before := (List.take_append_drop (j + 1) (front ++ tail ++ es)).symm
  have young' : (sndState a (proj ((front ++ tail ++ es).take (j + 1)))).synAcked = false := by
    rw [before, SendStream.proj_append] at young; exact young_before young
  have syn := waits_for_syn (fun pe inside => events pe (withPrefix_append_mem (by
    rw [before, SendStream.proj_append]; exact withPrefix_append_mem inside))) young' position (syns _ (List.take_prefix _ _))
  obtain ⟨is_, long⟩ := young_since young' syn
  obtain rfl := Option.some.inj (is_.symm.trans limit)
  by_cases late : (front ++ tail).length ≤ j
  · -- The expiry is in the call.
    have parts : (front ++ tail ++ es).take (j + 1) = front ++ tail ++ es.take (j + 1 - (front ++ tail).length) := by
      rw [List.take_append, List.take_of_length_le (by omega)]
    obtain ⟨since, stalled, long⟩ := long te hit
    rw [parts] at young' position stalled
    have start : WaitsFrom a (front ++ tail) t := by
      have whole := along tail.length
      rw [List.take_length] at whole
      intro y since position stalled
      refine waits y since ((whole.2.position whole.1).trans position) ?_
      unfold ordinaryRtoStallSince at stalled ⊢
      rwa [whole.2.origin, whole.2.stall]
    have := start.append young' (fun e here => unsent e (List.mem_of_mem_take here))
      (fun t c here => open_ t c (List.mem_of_mem_take here)) (fun e here => (now e (List.mem_of_mem_take here)).ge)
      y since position stalled
    omega
  · -- It was before, and then the connection would have closed.
    have behind : front.length ≤ j := Nat.le_of_not_lt fun inside => by
      rw [List.append_assoc, List.getElem?_append_left inside] at expired
      cases quiet.no_timer _ (List.mem_of_getElem? expired)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le behind
    rw [List.length_append] at late
    have there : tail[m]? = some (.timerExpired te) := by
      rwa [List.append_assoc, List.getElem?_append_right behind, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by omega)] at expired
    obtain ⟨inside, got⟩ := List.getElem?_eq_some_iff.mp there
    have parts : (front ++ tail ++ es).take (front.length + m + 1) = front ++ tail.take (m + 1) := by
      rw [List.take_append_of_le_length (by rw [List.length_append]; omega), Nat.add_assoc, List.take_length_add_append]
    have parts₀ : front₀ ++ tail.take (m + 1) = front₀ ++ tail.take m ++ [.timerExpired te] := by
      rw [← List.take_concat_get' _ _ inside, got, List.append_assoc]
    rw [parts] at young' syn silent position hit
    obtain ⟨proto, view⟩ := along (m + 1)
    have position₀ := (view.position proto).trans position
    have hit₀ := (reached_alike proto view y te 4 180001).trans hit
    have silent₀ := proto.answered.trans silent
    have limit₀ := (young_since (a := a₀) (tr := front₀ ++ tail.take (m + 1)) (y := y) (proto.core.2.2.2.trans young')
      (by rw [proto.core.1, view.origin]; exact syn)).1
    rw [parts₀] at position₀ hit₀ silent₀ limit₀
    rw [earliestRtoPosition_snoc_timer] at position₀
    rw [thresholds_timer] at limit₀
    have answered := answered_before (w := tail.drop (m + 1)) trace₀ live pending (by
      rw [List.append_assoc, ← got]; simp) position₀ limit₀ hit₀
    rw [show proj (front₀ ++ tail.take m ++ [.timerExpired te]) = proj (front₀ ++ tail.take m) by
      simp [proj, Entry.event?]] at silent₀
    cases answered.symm.trans silent₀

end TcpLayerLate
