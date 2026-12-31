import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Observers
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocExistingConn
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopRecoverable

set_option autoImplicit false

namespace TcpLayerTopHandshakeArriveIcmp

/-- A quiet ICMP entry extends the existing incarnation without changing
the protocol history or the observations supplied by the host. -/
theorem hostReads_snoc_icmp {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret M : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    {nm t : Nat} {ie : IcmpError M} {init : List (Inc M)} {inc : Inc M}
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (named : nm ∈ names log) (records : cs nm = init ++ [inc])
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log)
    (live : ended inc.proto = false)
    (time : ∀ e ∈ log, ∀ u, e.time = some u → u ≤ t)
    (valid : EvOk (cfgOf secret).host.mmsSAtOpen cs log (.conn nm ⟨some inc.pair, none, .entry (.icmp t ie)⟩)
      (cfgOf secret).host.dropListenSynFin)
    (ok : (extendLast inc (.entry (.icmp t ie))).Ok (ownConfig cfgOf nm) secret tolPpm cfg
      (hostStaleOffer log cs nm inc) (hostHandedOff log cs nm inc))
    (unique : ∀ n p, n ≠ nm →
      p ∈ (stateOf (init ++ [extendLast inc (.entry (.icmp t ie))])
        ((subLog nm log).length + 1) (awaitsAt nm log)).tcbs →
      p ∉ (recordAt cs log n).tcbs) :
    HostReads cfgOf secret tolPpm cfg
      (log ++ [.conn nm ⟨some inc.pair, none, .entry (.icmp t ie)⟩])
      (csSnoc cs nm init inc (.entry (.icmp t ie))) cookies := by
  let entry : Entry M := .icmp t ie
  let tag : Tagged M := ⟨some inc.pair, none, .entry entry⟩
  have protocol : (extendLast inc tag.ev).proto = inc.proto := by
    change proj (entries (extendLast inc (.entry entry)).log) = _
    rw [TcpLayerTopCloseHelpers.entries_extendLast_entry, TcpLayerTopDataRfc.proj_append]
    exact List.append_nil _
  have reopens := (reads.1 nm named).2.2.2.1
  rw [records] at reopens
  have contextual := TcpLayerTopTimersTickReads.incOk_extendMany_tickTags_no_receive
    (E := [entry]) (reads.1 nm named) records complete
    (by intro u; simp [entry]) (by intro r m; simp [entry, entries]) ok
  refine TcpLayerTopHandshakeHostLog.hostReads_snoc_existing_conn reads nm tag init inc named records
    (fun finished => by
      change ended (extendLast inc tag.ev).proto = true at finished
      rw [protocol, live] at finished
      cases finished)
    (incReopens_snoc_same_proto init inc tag.ev protocol reopens)
    (TcpLayerTopCloseHelpers.tagOk_some_nonopen inc.pair entry (by intro _ _ _ h; cases h) rfl)
    complete (by intro _ h; simp [tag, entry] at h) ?_ contextual valid
    (by intro _ _ h; simp [tag, entry] at h) ?_ ?_
    (by intro _ _ _ _ _ h; simp [tag, entry] at h)
  · apply HandoffIssChange.of_eq
    change (sndState inc.agreed (extendLast inc tag.ev).proto).iss = _
    rw [protocol]
  · intro e member u v read stamp
    obtain rfl : t = v := Option.some.inj stamp
    exact time e member u read
  · intro n p different member
    rw [awaitsAt_snoc nm nm tag log rfl] at member
    exact unique n p different member

end TcpLayerTopHandshakeArriveIcmp
