import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.AgreedSame
import TcpLayer.Lemmas.AgreedSame.Base
import TcpLayer.Lemmas.AgreedSame.User.Common
import TcpLayer.Lemmas.Data.AgreedIndep
import TcpLayer.Lemmas.Data.Rfc.HostRx.HostReadsSnocConnReceived
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.Host.ReadsSwap
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Common

/-! # `HostReads` when a record's live log is read under an `Agreed` that reads it the same

A crossed handshake can fix Timestamps or window scaling only with the peer's
`<SYN,ACK>`, after the peer's `<SYN>` was processed (RFC 7323 sections 2.2 and
3.2). From then on the record's last log is read under the `Agreed` value the
`<SYN,ACK>` completes. Where the two values read the log the same
(`TcpLayerTopAgreedSameBase.Same`) and the new one is allowed at every prefix
(`AgreedOk`), every host reading of the log and of its prefixes is the same
under either value: the phase (`stateOf`, `IncHostOpenOk`, the hard-ICMP
close) does not read it at all, the sequence in flight of a quoted segment
reads the send state, and the endpoint rules hold
(`TcpLayerTopAgreedSame.endpointTraceUntimed_agreed_same`).

* `hostReads_agreed_swap_same`: `HostReads` of the host's log with the record's
  last log read under `a'` instead, for a last log that is neither reopened
  nor resumed.
* `hostReads_snoc_conn_received_swap_same`: that, followed by
  `TcpLayerTopDataRfcHostRx.hostReads_snoc_conn_received`: the record takes a
  received segment into its last log and the log is read under `a'`.

The general lemmas on the swapped record list (`current_swap`,
`incAt_swap_pair`, `swapCs`, `evOk_of_readings`, the linking lemmas) are those
of `TcpLayerTopHandshakeHostReadsSwap`.
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopAgreedSameBase (Same same_append_left same_symm)
open TcpLayerTopHandshakeHostLog (totalOwn current_append_left current_append_right
  incAt_append_left incAt_append_right entries_append_hl)
open TcpLayerTopHandshakeHostReadsSwap (current_swap incAt_swap_pair getElem?_swap swapCs
  tsForNewAt_swap evOk_of_readings linked_swap pairsLinked_swap incReopens_replace_last
  toListenOk_of_readings)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeHostReadsSwapSame

variable {Message : Type}

/-! ## Prefixes of the last log -/

theorem same_prefix (L : Inc Message) {a' : Agreed} (h : Same L.agreed a' L.proto) (j : Nat) :
    Same L.agreed a' (proj (entries (L.carried ++ L.own.take j))) := by
  have hsplit : L.carried ++ L.own = (L.carried ++ L.own.take j) ++ L.own.drop j := by
    rw [List.append_assoc, List.take_append_drop]
  have h' : Same L.agreed a' (proj (entries (L.carried ++ L.own))) := h
  rw [hsplit, entries_append_hl, TcpLayerTopHandshakeSynSentAgreedUserCommon.proj_append] at h'
  exact same_append_left h'

/-! ## `stateOf` with the last log swapped: the phase does not read the `Agreed` value -/

theorem stateOf_swap (init : List (Inc Message)) (L : Inc Message) (a' : Agreed) (k : Nat)
    (aw : Option (Lookup.Awaits AddressesRoutes.Address)) :
    stateOf (init ++ [{ L with agreed := a' }]) k aw = stateOf (init ++ [L]) k aw := by
  unfold stateOf
  rcases current_swap init L a' k with h | ⟨h1, h2⟩
  · rw [h]
  · rw [h1, h2]
    dsimp only
    rw [TcpLayerTopDataAgreedIndep.phase_agreed_indep a' L.agreed]

section Readings

variable {cs : Nat → List (Inc Message)} {nm : Nat} {init : List (Inc Message)}
  {L : Inc Message} (a' : Agreed)

theorem recordAt_swap (hcs : cs nm = init ++ [L]) (pre : List (HostEv Message)) (n : Nat) :
    recordAt (swapCs cs nm init L a') pre n = recordAt cs pre n := by
  unfold recordAt swapCs
  by_cases hn : n = nm
  · subst hn
    simp only [↓reduceIte, hcs]
    exact stateOf_swap init L a' _ _
  · simp only [hn, ↓reduceIte]

theorem held_swap (hcs : cs nm = init ++ [L]) (pre : List (HostEv Message)) :
    held (swapCs cs nm init L a') pre = held cs pre := by
  unfold held
  simp only [recordAt_swap a' hcs]

theorem hardIcmpCloseOk_swap (hcs : cs nm = init ++ [L]) (hsame : Same L.agreed a' L.proto)
    {pre : List (HostEv Message)} {n t : Nat} {passive : Bool}
    (h : HardIcmpCloseOk cs pre n t passive) :
    HardIcmpCloseOk (swapCs cs nm init L a') pre n t passive := by
  by_cases hn : n = nm
  · subst hn
    obtain ⟨tag, e, c, evs, hlast, he, hcur, htcp, hquote, hhard, hcode, hin, hopen, hclose⟩ := h
    rw [hcs] at hcur
    rcases current_swap init L a' (subLog n pre).length with h' | ⟨h1, h2⟩
    · refine ⟨tag, e, c, evs, hlast, he, ?_, htcp, hquote, hhard, hcode, hin, hopen, hclose⟩
      unfold swapCs
      simp only [↓reduceIte]
      rw [h', hcur]
    · rw [h1] at hcur
      simp only [Option.some.injEq, Prod.mk.injEq] at hcur
      obtain ⟨rfl, rfl⟩ := hcur
      have hpre := same_prefix L hsame ((subLog n pre).length - totalOwn init)
      refine ⟨tag, e, { L with agreed := a' }, _, hlast, he, ?_, htcp, hquote, hhard, hcode, ?_,
        hopen, ?_⟩
      · unfold swapCs
        simp only [↓reduceIte]
        exact h2
      · dsimp only
        rw [TcpLayerTopAgreedSameUserCommon.seqInFlight_same a' L.agreed (same_symm hpre)]
        exact hin
      · dsimp only
        unfold CloseOk at hclose ⊢
        rw [TcpLayerTopDataAgreedIndep.phase_agreed_indep a' L.agreed]
        exact hclose
  · obtain ⟨tag, e, c, evs, hlast, he, hcur, rest⟩ := h
    refine ⟨tag, e, c, evs, hlast, he, ?_, rest⟩
    unfold swapCs
    simp only [hn, ↓reduceIte]
    exact hcur

end Readings

/-! ## `HostReads` with the last log swapped -/

/-- `HostReads` with the last log of record `nm` read under `a'`, for a last
log that is neither reopened nor resumed, which `last.agreed` and `a'` read
the same and whose every prefix allows `a'`. -/
theorem hostReads_agreed_swap_same {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {last : Inc Message}
    (a' : Agreed)
    (hreads : HostReads cfgOf secret tolPpm cfg log cs)
    (hcs_nm : cs nm = init ++ [last])
    (hreo : last.start ≠ .reopened) (hres : last.start.isResumed = false)
    (hsame : Same last.agreed a' last.proto)
    (hag : ∀ net, network last.pair = some net → ∀ pe ∈ withPrefix last.proto,
      AgreedOk net.version (cfgOf secret).rcvShiftWanted (pe.1 ++ [pe.2]) a')
    (hclk : ∀ net, network last.pair = some net → a'.tsOk = true →
      (txs last.proto).any (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
      TsClockOk (cfgOf secret).clock tolPpm (bytesSent last.proto) mslMs) :
    HostReads cfgOf secret tolPpm cfg log (swapCs cs nm init last a') := by
  obtain ⟨hrecs, hevok, ⟨hopen1, hopen2⟩, huniq, hact, hlisten, htol, hpw⟩ := hreads
  have hrec := recordAt_swap a' hcs_nm
  have hheld := held_swap a' hcs_nm
  have hts := tsForNewAt_swap (L := last) a' hcs_nm
  have hcsn : swapCs cs nm init last a' nm = init ++ [{ last with agreed := a' }] := by
    unfold swapCs; simp
  have hcso : ∀ n, n ≠ nm → swapCs cs nm init last a' n = cs n := by
    intro n hn; unfold swapCs; simp [hn]
  refine ⟨?_, ?_, ⟨hopen1, ?_⟩, ?_, ?_, ?_, ?_, hpw⟩
  -- RecReads of every record
  · intro n hn
    by_cases heq : n = nm
    · subst heq
      rw [hcsn]
      have hr := hrecs n hn
      rw [hcs_nm] at hr
      obtain ⟨hfirst, hlink, hplink, hreop, hlastend, hflat, hpw', htag, hok⟩ := hr
      refine ⟨?_, linked_swap last a' hres none init hlink, pairsLinked_swap last a' init hplink,
        incReopens_replace_last cfgOf secret tolPpm last ({ last with agreed := a' } : Inc Message)
          rfl hreo hres init hreop, ?_, ?_, hpw',
        ?_, ?_⟩
      · obtain ⟨c, rest, heq, hs, hc⟩ := hfirst
        cases init with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨hlc, -⟩ := heq
          subst hlc
          exact ⟨{ last with agreed := a' }, [], rfl, hs, hc⟩
        | cons i init' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨hic, -⟩ := heq
          subst hic
          exact ⟨i, init' ++ [{ last with agreed := a' }], rfl, hs, hc⟩
      · intro c hc hend
        rw [List.getLast?_append, List.getLast?_singleton] at hc
        simp only [Option.some_or, Option.some.injEq] at hc
        subst hc
        exact hlastend last (by rw [List.getLast?_append, List.getLast?_singleton]; rfl) hend
      · rw [hflat]
        simp only [List.map_append, List.map_cons, List.map_nil]
      · intro k x hx
        obtain ⟨c0, hc0, htag0⟩ := htag k x hx
        have hp := incAt_swap_pair init last a' k
        rw [hc0] at hp
        cases hi : incAt (init ++ [{ last with agreed := a' }]) k with
        | none => rw [hi] at hp; cases hp
        | some c =>
          rw [hi] at hp
          simp only [Option.map_some, Option.some.injEq] at hp
          exact ⟨c, rfl, by rw [hp]; exact htag0⟩
      · intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hok c (List.mem_append_left _ hc)
        · simp only [List.mem_singleton] at hc
          subst hc
          obtain ⟨net, hnet, hev, htr⟩ := hok last (List.mem_append_right _ (List.mem_singleton_self _))
          exact ⟨net, hnet, hev,
            TcpLayerTopAgreedSame.endpointTraceUntimed_agreed_same cfgOf secret net tolPpm cfg
              last.agreed a' _ hsame (hag net hnet) htr (hclk net hnet)⟩
    · rw [hcso n heq]
      exact hrecs n hn
  -- EvOk
  · intro i e hi
    exact evOk_of_readings (hheld _).symm (fun n => (hrec _ n).symm) (fun n => (hts _ n).symm)
      (fun n t p hh => hardIcmpCloseOk_swap a' hcs_nm hsame hh) (hevok i e hi)
  -- IncHostOpenOk: refusals
  · intro i t l la hi
    obtain ⟨n, hn, c, evs, hcur, hend', hp1, hp2, hdisj⟩ := hopen2 i t l la hi
    by_cases heqn : n = nm
    · subst heqn
      rw [hcs_nm] at hcur
      rcases current_swap init last a' (subLog n (log.take i)).length with h' | ⟨h1, h2⟩
      · exact ⟨n, hn, c, evs, by rw [hcsn, h', hcur], hend', hp1, hp2, hdisj⟩
      · rw [h1] at hcur
        simp only [Option.some.injEq, Prod.mk.injEq] at hcur
        obtain ⟨rfl, rfl⟩ := hcur
        have hph := TcpLayerTopDataAgreedIndep.phase_agreed_indep a' last.agreed
          (proj (entries (last.carried ++ last.own.take
            ((subLog n (log.take i)).length - totalOwn init))))
        refine ⟨n, hn, { last with agreed := a' }, _, by rw [hcsn]; exact h2, hend', ?_, ?_, ?_⟩
        · dsimp only; rw [hph]; exact hp1
        · dsimp only; rw [hph]; exact hp2
        · dsimp only; rw [hph]; exact hdisj
    · exact ⟨n, hn, c, evs, by rw [hcso n heqn]; exact hcur, hend', hp1, hp2, hdisj⟩
  -- 4-tuple uniqueness
  · intro i n1 n2 p hne h1 h2
    rw [hrec] at h1 h2
    exact huniq i n1 n2 p hne h1 h2
  -- active OPEN collision
  · intro i n y t l b r p hi hy hp n' hne
    rw [hrec]
    apply hact i n y t l b r p hi hy _ n' hne
    rcases hp with hp | ⟨c, hinc, hcp⟩
    · exact Or.inl hp
    · by_cases heqn : n = nm
      · subst heqn
        rw [hcsn] at hinc
        have hpair := incAt_swap_pair init last a' (subLog n (log.take i)).length
        rw [hinc] at hpair
        cases hi0 : incAt (init ++ [last]) (subLog n (log.take i)).length with
        | none => rw [hi0] at hpair; cases hpair
        | some c0 =>
          rw [hi0] at hpair
          simp only [Option.map_some, Option.some.injEq] at hpair
          exact Or.inr ⟨c0, by rw [hcs_nm]; exact hi0, by rw [← hpair]; exact hcp⟩
      · exact Or.inr ⟨c, by rw [← hcso n heqn]; exact hinc, hcp⟩
  -- listener uniqueness
  · intro i n1 n2 aw1 aw2 hne h1 h2
    rw [hrec] at h1 h2
    exact hlisten i n1 n2 aw1 aw2 hne h1 h2
  -- ToListenOk
  · refine toListenOk_of_readings hrec ?_ ?_ ?_ htol
    · intro n
      by_cases heqn : n = nm
      · subst heqn
        rw [hcsn, hcs_nm]
        simp only [List.map_append, List.map_cons, List.map_nil]
      · rw [hcso n heqn]
    · intro n
      by_cases heqn : n = nm
      · subst heqn
        rw [hcsn, hcs_nm]
        simp only [List.map_append, List.map_cons, List.map_nil]
      · rw [hcso n heqn]
    · intro n idx c hc hend hns
      by_cases heqn : n = nm
      · subst heqn
        rw [hcsn] at hc
        rcases getElem?_swap init last a' idx c hc with hc' | ⟨rfl, hc'⟩
        · exact ⟨c, by rw [hcs_nm]; exact hc', hend, hns⟩
        · exact ⟨last, by rw [hcs_nm]; exact hc', hend, hns⟩
      · exact ⟨c, by rw [← hcso n heqn]; exact hc, hend, hns⟩

#print axioms hostReads_agreed_swap_same

/-- The record `nm` takes a received segment into its last log, and that log is
read under `a'`: `hostReads_agreed_swap_same`, then
`TcpLayerTopDataRfcHostRx.hostReads_snoc_conn_received`. -/
theorem hostReads_snoc_conn_received_swap_same {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {last : Inc Message} {x : Rx} {m : RecvMore}
    (a' : Agreed)
    (hreads : HostReads cfgOf secret tolPpm cfg log cs)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (hreo : last.start ≠ .reopened) (hres : last.start.isResumed = false)
    (hsame : Same last.agreed a' last.proto)
    (hag : ∀ net, network last.pair = some net → ∀ pe ∈ withPrefix last.proto,
      AgreedOk net.version (cfgOf secret).rcvShiftWanted (pe.1 ++ [pe.2]) a')
    (hend : ended last.proto = false)
    (hph : phase last.agreed last.proto ≠ .start)
    (htime : ∀ ev ∈ log, ∀ te, ev.time = some te → te ≤ x.t)
    (hlast_ok : ({ last with agreed := a', own := last.own ++ [.entry (.received x m)] } : Inc Message).Ok
      cfgOf secret tolPpm cfg)
    (hfits : x.seg.header.dstPort = last.pair.localSocket.port ∧
      x.seg.header.srcPort = last.pair.remoteSocket.port ∧
      m.localAddress = last.pair.localSocket.address)
    (hno_reopen_act : x.d.action ≠ .toListen ∧ x.d.action ≠ .reopen)
    (hdispatch : Lookup.Dispatch (held cs log) last.pair x.arrival (.tcb last.pair)) :
    HostReads cfgOf secret tolPpm cfg
      (log ++ [.conn nm ⟨some last.pair, none, .entry (.received x m)⟩])
      (fun n => if n = nm then
        init ++ [{ last with agreed := a', own := last.own ++ [.entry (.received x m)] }] else cs n) := by
  have hsw := hostReads_agreed_swap_same a' hreads hcs_nm hreo hres hsame hag
    (fun _ _ => TcpLayerTopHandshakeHostReadsSwap.tsClockClause_of_ok_snoc_received last a' x m hlast_ok)
  have hcsn : swapCs cs nm init last a' nm = init ++ [{ last with agreed := a' }] := by
    unfold swapCs; simp
  have hrecs := (hreads.1 nm hmem)
  rw [hcs_nm] at hrecs
  have hreop := incReopens_replace_last cfgOf secret tolPpm last
    { last with agreed := a', own := last.own ++ [.entry (.received x m)] } rfl hreo hres init
    hrecs.2.2.2.1
  have hph' : phase ({ last with agreed := a' } : Inc Message).agreed
      ({ last with agreed := a' } : Inc Message).proto ≠ .start := by
    show phase a' last.proto ≠ .start
    rw [TcpLayerTopDataAgreedIndep.phase_agreed_indep a' last.agreed]
    exact hph
  have step := TcpLayerTopDataRfcHostRx.hostReads_snoc_conn_received (last := { last with agreed := a' })
    (x := x) (m := m) hsw hmem hcsn hend hph' htime hlast_ok hfits hno_reopen_act hreop
    (by rw [held_swap a' hcs_nm]; exact hdispatch)
  have hfun : (fun n => if n = nm then
        init ++ [{ ({ last with agreed := a' } : Inc Message) with
          own := ({ last with agreed := a' } : Inc Message).own ++ [.entry (.received x m)] }]
        else swapCs cs nm init last a' n) =
      (fun n => if n = nm then
        init ++ [{ last with agreed := a', own := last.own ++ [.entry (.received x m)] }] else cs n) := by
    funext n
    by_cases hn : n = nm
    · simp only [hn, ↓reduceIte]
    · unfold swapCs; simp only [hn, ↓reduceIte]
  rw [hfun] at step
  exact step

#print axioms hostReads_snoc_conn_received_swap_same

end TcpLayerTopHandshakeHostReadsSwapSame
