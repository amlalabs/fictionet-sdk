import TcpLayer.Top.Wake.RowWakes
import TcpLayer.Lemmas.Late.SynTimer
import TcpLayer.Top.Wake.InTime

/-! # Until our SYN is acknowledged, TCP's wake comes no later than the timeout of the last SYN sent

"When the segment is put on the retransmission queue, a timer is started" (RFC 9293 3.4), and it is the SYN's as long as no
ACK takes the SYN from the queue. The wake is no later than the timeout after the last SYN sent, and no timeout came since;
or an expiry waits for its segment and the wake is at once; or the layer below put the connection off (`PutOff`); or R2
stopped the SYN (`StoppedByR2`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {w : U64}

theorem wake_by_syn (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false)
    (young : (sndState c.agreed (proj (entries log))).synAcked = false) (sent : ourSyns (proj (entries log)) ≠ [])
    {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : ∀ syn rest, peerSyns (proj (entries log)) = syn :: rest → syn.wsValues ≠ [] →
      c.agreed.sndShift = effectiveShift (option syn.wsValues) ∨
        (c.agreed.sndShift = 0 ∧ (ourSyns (proj (entries log))).any (·.wsValues.isEmpty) = true))
    {t : Nat} (later : s.clock.val ≤ t) :
    (∃ before x more after, entries log = before ++ .sent x more :: after ∧ x.seg.isSyn = true ∧
        (∀ z m, .sent z m ∈ after → z.seg.isSyn = false) ∧ (∀ at_, .timerExpired at_ ∉ after) ∧
        (w.val : Rat) ≤ x.t + TcpLayerRtoWhole.wholeRto tcpEndpointConfig.rto c.agreed (entries log)) ∨
      w.val = 0 ∨ PutOff mem s nm ∨
        ∃ y, (sndState c.agreed (proj (entries log))).iss = some y ∧
          earliestRtoPosition c.agreed (entries log) = some y ∧ StoppedByR2 c.agreed (entries log) y t := by
  obtain ⟨member, same⟩ := open_now reads named now_
  obtain ⟨_, _, _, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c member
  rw [← same] at trace
  by_cases answered : RetransmittedOnExpiry c.agreed (entries log)
  · obtain ⟨before, x, more, after, split, syn, last, quiet, waits, starts⟩ :=
      TcpLayerLate.last_syn_starts trace.1 trace.2.1 trace.events_ok trace.congestion_records answered live young sent
    refine (wake_by_resend rel (row_wakes rel run) reads named now_ live waits first took).imp
      (fun ⟨k, e, at_, is_, _, by_⟩ => ?_) (.inr ∘ .inl)
    refine ⟨before, x, more, after, split, syn, last, quiet, by_.trans (add_le_add ?_ ?_)⟩
    · exact_mod_cast starts k e at_ is_
    · exact TcpLayerLate.timeout_grows (cap := 60000) rfl (by decide) (by decide) (by decide) (by decide) trace.2.2.2.2.2.2.2.2.1 young _
  · obtain ⟨_, there⟩ := List.exists_mem_of_ne_nil _ sent
    obtain ⟨among, syn⟩ := List.mem_filter.mp there
    obtain ⟨x, went, rfl⟩ := List.mem_map.mp among
    obtain ⟨iss, -, waits⟩ := TcpLayerLate.syn_waits trace.events_ok young went syn
    exact .inr ((wake_by_expired rel (row_wakes rel run) reads named now_ live answered waits first took later).imp_right
      (.imp_right fun stopped => ⟨_, iss, waits, stopped⟩))

end TcpTop
