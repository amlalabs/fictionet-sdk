import RfcFormTcpReading
import TcpProtoSpec.SendStream
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.HostRx.HostReadsSnocConnReceivedOfTcb
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Host.NoProcAgreed
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.SynSent.Agreed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Common
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.OpensFrame

/-! # `HostReads` when a record's live log is read under another `Agreed`

An active OPEN starts its connection log with one `Agreed` value, but the
values the connection runs with are fixed by the peer's `<SYN,ACK>` or
crossing `<SYN>` (RFC 9293 section 3.10.7.3, RFC 7323 sections 2.2 and 3.2).
While the log has processed no segment (`NoProc`), every host reading of it
and of its prefixes is the same under either value: the phase (`stateOf`,
`IncHostOpenOk`, the hard-ICMP close), the timestamp offer for a new SYN
(`tsForNewAt`), the sequence in flight of a quoted segment, and the endpoint
rules (`endpointTraceUntimed_agreed_noProc`).

* `hostReads_agreed_swap`: `HostReads` of the host's log with the record's
  last log read under `a'` instead, for a last log started fresh or in
  LISTEN (not reopened, not resumed) with no processed segment.
* `hostReads_snoc_conn_received_swap`: that, followed by
  `TcpLayerTopDataRfcHostRx.hostReads_snoc_conn_received`: the record takes
  a received segment into its last log and the log is read under `a'`.
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc noProc_append_left)
open TcpLayerTopHandshakeHostLog (totalOwn current_append_left current_append_right
  incAt_append_left incAt_append_right entries_append_hl)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeHostReadsSwap

variable {Message : Type}

/-! ## Prefixes of a log with no processed segment -/

theorem noProc_prefix (L : Inc Message) (hnp : NoProc L.proto) (j : Nat) :
    NoProc (proj (entries (L.carried ++ L.own.take j))) := by
  have hsplit : L.carried ++ L.own = (L.carried ++ L.own.take j) ++ L.own.drop j := by
    rw [List.append_assoc, List.take_append_drop]
  have h : NoProc (proj (entries (L.carried ++ L.own))) := hnp
  rw [hsplit, entries_append_hl, TcpLayerTopHandshakeSynSentAgreedUserCommon.proj_append] at h
  exact noProc_append_left h

/-! ## `current`, `incAt`, `stateOf` with the last log swapped -/

theorem current_swap (init : List (Inc Message)) (L : Inc Message) (a' : Agreed) (k : Nat) :
    current (init ++ [{ L with agreed := a' }]) k = current (init ++ [L]) k ∨
    (current (init ++ [L]) k = some (L, L.carried ++ L.own.take (k - totalOwn init)) ∧
      current (init ++ [{ L with agreed := a' }]) k =
        some ({ L with agreed := a' }, L.carried ++ L.own.take (k - totalOwn init))) := by
  by_cases hk : k < totalOwn init
  · left
    rw [current_append_left init _ hk, current_append_left init _ hk]
  · right
    rw [current_append_right init [L] (by simp) (by omega),
      current_append_right init _ (by simp) (by omega)]
    exact ⟨rfl, rfl⟩

theorem incAt_swap_pair (init : List (Inc Message)) (L : Inc Message) (a' : Agreed) (k : Nat) :
    (incAt (init ++ [{ L with agreed := a' }]) k).map Inc.pair =
      (incAt (init ++ [L]) k).map Inc.pair := by
  by_cases hk : k < totalOwn init
  · rw [incAt_append_left init _ hk, incAt_append_left init _ hk]
  · rw [incAt_append_right init [L] (by omega), incAt_append_right init _ (by omega)]
    unfold incAt
    by_cases hl : k - totalOwn init < L.own.length
    · have hl' : k - totalOwn init < ({ L with agreed := a' } : Inc Message).own.length := hl
      simp only [hl, hl', ↓reduceIte, Option.map_some]
    · have hl' : ¬ k - totalOwn init < ({ L with agreed := a' } : Inc Message).own.length := hl
      simp only [hl, hl', ↓reduceIte]

theorem stateOf_swap (init : List (Inc Message)) (L : Inc Message) (a' : Agreed)
    (hnp : NoProc L.proto) (k : Nat) (aw : Option (Lookup.Awaits AddressesRoutes.Address)) :
    stateOf (init ++ [{ L with agreed := a' }]) k aw = stateOf (init ++ [L]) k aw := by
  unfold stateOf
  rcases current_swap init L a' k with h | ⟨h1, h2⟩
  · rw [h]
  · rw [h1, h2]
    dsimp only
    rw [TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed a' L.agreed
      (noProc_prefix L hnp _)]

theorem getElem?_swap (init : List (Inc Message)) (L : Inc Message) (a' : Agreed) (idx : Nat)
    (c : Inc Message) (h : (init ++ [{ L with agreed := a' }])[idx]? = some c) :
    (init ++ [L])[idx]? = some c ∨ (c = { L with agreed := a' } ∧ (init ++ [L])[idx]? = some L) := by
  by_cases hi : idx < init.length
  · rw [List.getElem?_append_left hi] at h ⊢
    exact Or.inl h
  · rw [List.getElem?_append_right (by omega)] at h ⊢
    cases hd : idx - init.length with
    | zero =>
      rw [hd] at h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      exact Or.inr ⟨h.symm, rfl⟩
    | succ j =>
      rw [hd] at h
      simp at h

/-! ## The record readings -/

section Readings

variable {cs : Nat → List (Inc Message)} {nm : Nat} {init : List (Inc Message)}
  {L : Inc Message} (a' : Agreed)

/-- The record logs with the last log of `nm` read under `a'`. -/
def swapCs (cs : Nat → List (Inc Message)) (nm : Nat) (init : List (Inc Message))
    (L : Inc Message) (a' : Agreed) : Nat → List (Inc Message) :=
  fun n => if n = nm then init ++ [{ L with agreed := a' }] else cs n

theorem recordAt_swap (hcs : cs nm = init ++ [L]) (hnp : NoProc L.proto)
    (pre : List (HostEv Message)) (n : Nat) :
    recordAt (swapCs cs nm init L a') pre n = recordAt cs pre n := by
  unfold recordAt swapCs
  by_cases hn : n = nm
  · subst hn
    simp only [↓reduceIte, hcs]
    exact stateOf_swap init L a' hnp _ _
  · simp only [hn, ↓reduceIte]

theorem held_swap (hcs : cs nm = init ++ [L]) (hnp : NoProc L.proto)
    (pre : List (HostEv Message)) :
    held (swapCs cs nm init L a') pre = held cs pre := by
  unfold held
  simp only [recordAt_swap a' hcs hnp]

theorem tsForNewAt_swap (hcs : cs nm = init ++ [L]) (pre : List (HostEv Message)) (n : Nat) :
    tsForNewAt (swapCs cs nm init L a') pre n = tsForNewAt cs pre n := by
  unfold tsForNewAt swapCs
  by_cases hn : n = nm
  · subst hn
    simp only [↓reduceIte, hcs]
    rcases current_swap init L a' (subLog n pre).length with h | ⟨h1, h2⟩
    · rw [h]
    · rw [h1, h2]
      rfl
  · simp only [hn, ↓reduceIte]

theorem hardIcmpCloseOk_swap (hcs : cs nm = init ++ [L]) (hnp : NoProc L.proto)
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
      have hpre := noProc_prefix L hnp ((subLog n pre).length - totalOwn init)
      refine ⟨tag, e, { L with agreed := a' }, _, hlast, he, ?_, htcp, hquote, hhard, hcode, ?_,
        hopen, ?_⟩
      · unfold swapCs
        simp only [↓reduceIte]
        exact h2
      · dsimp only
        rw [TcpLayerTopHandshakeSynSentAgreedUserCommon.seqInFlight_noProc a' L.agreed hpre]
        exact hin
      · dsimp only
        unfold CloseOk at hclose ⊢
        rw [TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed a' L.agreed hpre]
        exact hclose
  · obtain ⟨tag, e, c, evs, hlast, he, hcur, rest⟩ := h
    refine ⟨tag, e, c, evs, hlast, he, ?_, rest⟩
    unfold swapCs
    simp only [hn, ↓reduceIte]
    exact hcur

theorem kept_swap (hcs : cs nm = init ++ [L]) (hnp : NoProc L.proto)
    (pre : List (HostEv Message)) :
    kept (swapCs cs nm init L a') pre = kept cs pre := by
  unfold kept
  apply List.flatMap_congr
  intro n _
  unfold keptAt swapCs
  by_cases hn : n = nm
  · subst hn
    simp only [↓reduceIte, hcs]
    rcases current_swap init L a' (subLog n pre).length with h | ⟨h1, h2⟩
    · rw [h]
    · rw [h1, h2]
      cases awaitsAt n pre with
      | none => rfl
      | some w =>
        dsimp only
        rw [TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed a' L.agreed
          (noProc_prefix L hnp ((subLog n pre).length - totalOwn init))]
  · simp only [hn, ↓reduceIte]

end Readings

/-- `EvOk` from the same readings, the hard-ICMP close carried by `hhard`
(as `TcpLayerTopHandshakeHostLog.evOk_congr`, whose `hardIcmpKey` premise
compares the `Agreed` itself). -/
theorem evOk_of_readings {mmsS : TcpProtoSpec.IpVersion → Nat} {cs1 cs2 : Nat → List (Inc Message)} {pre : List (HostEv Message)}
    {e : HostEv Message}
    (hheld : held cs1 pre = held cs2 pre)
    (hrec : ∀ n, recordAt cs1 pre n = recordAt cs2 pre n)
    (hts : ∀ n, tsForNewAt cs1 pre n = tsForNewAt cs2 pre n)
    (hhard : ∀ n t passive, HardIcmpCloseOk cs1 pre n t passive →
      HardIcmpCloseOk cs2 pre n t passive)
    (hkept : kept cs1 pre = kept cs2 pre) {dropSynFin : Bool} {ck : Option Cookie.Keyed} :
    EvOk mmsS cs1 pre e dropSynFin ck → EvOk mmsS cs2 pre e dropSynFin ck := by
  intro hev
  cases e with
  | conn n x =>
    have hr := hrec n
    rcases x with ⟨xp, xo, xev⟩
    unfold EvOk at hev ⊢
    dsimp only at hev ⊢
    cases xev with
    | entry ent =>
      cases ent with
      | received r m =>
        cases xp with
        | none => exact hev
        | some p =>
          obtain ⟨w, hdisp, hhold, hlis⟩ := hev
          refine ⟨w, by rwa [← hheld], ?_, hlis⟩
          cases w with
          | tcb q => unfold Holds at hhold ⊢; rwa [← hr]
          | listen l => unfold Holds at hhold ⊢; rwa [← hr]
          | _ => exact hhold
      | icmp t ie =>
        obtain ⟨p, hpr, hqp, hhold, hpq⟩ := hev
        refine ⟨p, hpr, hqp, ?_, hpq⟩
        unfold Holds at hhold ⊢; rwa [← hr]
      | wire event =>
        cases event with
        | closed t cause =>
          cases cause with
          | hardIcmp passive => exact hhard n t passive hev
          | _ => exact hev
        | _ => exact hev
      | _ => exact hev
    | dropped t bs e' =>
      cases xp with
      | none => exact hev
      | some p => unfold Holds at hev ⊢; rwa [← hr]
    | reset t bs e' =>
      cases xp with
      | none => exact hev
      | some p => unfold Holds at hev ⊢; rwa [← hr]
    | rebuilt _ => exact hev
  | closed t a r =>
    unfold EvOk at hev ⊢
    rwa [← hheld]
  | listen t n a r =>
    unfold EvOk at hev ⊢
    obtain ⟨h1, h2, h3, l, hdisp, hhold, hok⟩ := hev
    refine ⟨h1, h2, h3, l, by rwa [← hheld], ?_, by rw [← hts n]; exact hok⟩
    unfold Holds at hhold ⊢; rwa [← hrec n]
  | ignored t a =>
    unfold EvOk at hev ⊢
    rwa [← hheld]
  | discarded t src dst s e' => exact hev
  | refused t l la why => exact hev
  | cookie t a r =>
    unfold EvOk at hev ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hev
    exact ⟨h1, h2, h3, h4, by rwa [← hheld], by rwa [← hheld], by rwa [← hkept], h8⟩
  | cookieHeld t a =>
    unfold EvOk at hev ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hev
    exact ⟨h1, h2, h3, by rwa [← hheld], by rwa [← hheld], by rwa [← hkept], h7⟩
  | dropped t a why =>
    cases why with
    | mappedSyn =>
      unfold EvOk at hev ⊢
      rwa [← hheld, ← hkept]

/-! ## The record's log list with the last log swapped -/

theorem follows_swap (b : Option (Conn Message)) (c : Conn Message) (L : Conn Message)
    (a' : Agreed) (hres : L.start.isResumed = false) (h : Follows b c L) :
    Follows b c { L with agreed := a' } := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  cases hs : L.start with
  | resumed r => rw [hs] at hres; cases hres
  | fresh => simp only [hs] at h3 ⊢; exact h3
  | listen => simp only [hs] at h3 ⊢; exact h3
  | reopened => simp only [hs] at h3 ⊢; exact h3

theorem linked_swap (L : Inc Message) (a' : Agreed) (hres : L.start.isResumed = false) :
    ∀ (b : Option (Conn Message)) (init : List (Inc Message)),
      Linked b ((init ++ [L]).map Inc.toConn) →
      Linked b ((init ++ [{ L with agreed := a' }]).map Inc.toConn)
  | _, [], _ => trivial
  | b, [c], h => ⟨follows_swap b c.toConn L.toConn a' hres h.1, trivial⟩
  | _, c :: d :: rest, h => ⟨h.1, linked_swap L a' hres (some c.toConn) (d :: rest) h.2⟩

theorem pairsLinked_swap (L : Inc Message) (a' : Agreed) :
    ∀ (init : List (Inc Message)), PairsLinked (init ++ [L]) →
      PairsLinked (init ++ [{ L with agreed := a' }])
  | [], _ => trivial
  | [_], h => ⟨h.1, trivial⟩
  | _ :: d :: rest, h => ⟨h.1, pairsLinked_swap L a' (d :: rest) h.2⟩

/-- `IncReopens` with the last log replaced by one with the same start, which is
neither reopened nor resumed. -/
theorem incReopens_replace_last {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (tolPpm : Nat) (L L₂ : Inc Message) (hstart : L₂.start = L.start)
    (hreo : L.start ≠ .reopened) (hres : L.start.isResumed = false) :
    ∀ (init : List (Inc Message)), IncReopens cfgOf secret tolPpm (init ++ [L]) →
      IncReopens cfgOf secret tolPpm (init ++ [L₂])
  | [], _ => trivial
  | [_], _ => ⟨fun hc => absurd (hstart ▸ hc) hreo, trivial⟩
  | b :: c :: rest, h => by
    refine ⟨fun hc net hn => ?_, incReopens_replace_last cfgOf secret tolPpm L L₂ hstart hreo hres
      (c :: rest) h.2⟩
    have hown : resumedOwn ((List.append rest [L₂]).map Inc.toConn) =
        resumedOwn ((List.append rest [L]).map Inc.toConn) := by
      cases rest with
      | nil =>
        simp only [List.append, List.map_cons, List.map_nil, resumedOwn]
        rw [show L₂.toConn.start = L.start from hstart]
        rw [show L.toConn.start = L.start from rfl, hres]
        rfl
      | cons _ _ => rfl
    have := h.1 hc net hn
    rw [hown]
    exact this

/-! ## `HostReads` with the last log swapped -/

theorem foldl_own_eq :
    ∀ (l1 l2 : List (Inc Message)) (acc : Nat), l1.map (fun c : Inc Message => c.own) = l2.map (fun c : Inc Message => c.own) →
      l1.foldl (fun acc x => acc + x.own.length) acc = l2.foldl (fun acc x => acc + x.own.length) acc
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, acc, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.foldl_cons]
    rw [h.1]
    exact foldl_own_eq xs ys _ h.2

theorem toListenOk_of_readings {log : List (HostEv Message)} {cs1 cs2 : Nat → List (Inc Message)}
    (hstart : ∀ n, (cs1 n).map (·.start) = (cs2 n).map (·.start))
    (hlive : ∀ (n idx : Nat) (c : Inc Message), (cs1 n)[idx]? = some c → ended c.proto = true →
      nextStart c.toConn = .listen →
      ∃ c0 : Inc Message, (cs2 n)[idx]? = some c0 ∧ ended c0.proto = true ∧ nextStart c0.toConn = .listen)
    (h : ToListenOk log cs2) : ToListenOk log cs1 := by
  intro n hn idx c hc hend hns
  obtain ⟨c0, hc0, hend0, hns0⟩ := hlive n idx c hc hend hns
  obtain ⟨d2, hd2, hst2⟩ := h n hn idx c0 hc0 hend0 hns0
  have hnext : ((cs1 n)[idx + 1]?).map (·.start) = ((cs2 n)[idx + 1]?).map (·.start) := by
    rw [← List.getElem?_map, ← List.getElem?_map, hstart n]
  rw [hd2] at hnext
  cases h1 : (cs1 n)[idx + 1]? with
  | none => rw [h1] at hnext; simp at hnext
  | some d1 =>
    rw [h1] at hnext
    simp only [Option.map_some, Option.some.injEq] at hnext
    exact ⟨d1, rfl, hnext.trans hst2⟩

/-- `HostReads` with the last log of record `nm` read under `a'`, for a last
log started fresh or in LISTEN with no processed segment. -/
theorem hostReads_agreed_swap {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {last : Inc Message}
    (a' : Agreed)
    (hreads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (hstart : last.start = .fresh ∨ last.start = .listen)
    (hnp : NoProc last.proto)
    (hclk : ∀ net, network last.pair = some net → a'.tsOk = true →
      (txs last.proto).any (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
      TsClockOk ((cfgOf secret).of nm).clock tolPpm (bytesSent last.proto) mslMs) :
    HostReads cfgOf secret tolPpm cfg log (swapCs cs nm init last a') cookies := by
  have hres : last.start.isResumed = false := by rcases hstart with h | h <;> rw [h] <;> rfl
  have hreo : last.start ≠ .reopened := by rcases hstart with h | h <;> rw [h] <;> decide
  have hwhole := hreads
  obtain ⟨hrecs, hevok, ⟨hopen1, hopen2⟩, huniq, hact, htol, hpw, -, cookieOpens⟩ := hreads
  have hrec := recordAt_swap a' hcs_nm hnp
  have hheld := held_swap a' hcs_nm hnp
  have hts := tsForNewAt_swap (L := last) a' hcs_nm
  have hcsn : swapCs cs nm init last a' nm = init ++ [{ last with agreed := a' }] := by
    unfold swapCs; simp
  have hcso : ∀ n, n ≠ nm → swapCs cs nm init last a' n = cs n := by
    intro n hn; unfold swapCs; simp [hn]
  have hlastOk := TcpLayerTopFrameHostNoProcAgreed.incOk_swapped hwhole hmem hcs_nm hcsn hcso hnp
    hclk hrec hts
  have hotherReads := fun n (hne : n ≠ nm) (hn : n ∈ names log) =>
    TcpLayerTopFrameHostNoProcAgreed.recReads_other hwhole hmem hcs_nm hcsn hcso hnp hrec hts hne hn
  refine ⟨?_, ?_, ⟨hopen1, ?_⟩, ?_, ?_, ?_, hpw,
    TcpLayerTopFrameHostNoProcAgreed.handOffsOk_swapped hwhole hmem hcs_nm hcsn hcso hnp hrec,
    TcpLayerCookie.cookieOpensOk_congr cookieOpens (fun i _ n _ => hrec _ n)⟩
  -- RecReads of every record
  · intro n hn
    by_cases heq : n = nm
    · subst heq
      rw [hcsn]
      have hr := hrecs n hn
      rw [hcs_nm] at hr
      obtain ⟨hfirst, hlink, hplink, hreop, hlastend, hflat, hpw', htag, hok⟩ := hr
      refine ⟨?_, linked_swap last a' hres none init hlink, pairsLinked_swap last a' init hplink,
        incReopens_replace_last (ownConfig cfgOf n) secret tolPpm last ({ last with agreed := a' } : Inc Message)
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
        exact hlastOk c (by rw [hcsn]; exact hc)
    · exact hotherReads n heq hn
  -- EvOk
  · intro i e hi
    exact evOk_of_readings (hheld _).symm (fun n => (hrec _ n).symm) (fun n => (hts _ n).symm)
      (fun n t p hh => hardIcmpCloseOk_swap a' hcs_nm hnp hh) (kept_swap a' hcs_nm hnp _).symm
      (hevok i e hi)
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
        have hph := TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed a' last.agreed
          (noProc_prefix last hnp ((subLog n (log.take i)).length - totalOwn init))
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
  -- ToListenOk
  · refine toListenOk_of_readings ?_ ?_ htol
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

#print axioms hostReads_agreed_swap

/-- RFC 7323 section 5.4's clock clause of the last log, read under `a'`, from the
correct log with one received segment added under `a'`: a received segment sends no octet. -/
theorem tsClockClause_of_ok_snoc_received {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} (last : Inc Message) (a' : Agreed) (x : Rx) (m : RecvMore)
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (hok : ({ last with agreed := a', own := last.own ++ [.entry (.received x m)] } : Inc Message).Ok
      cfgOf secret tolPpm cfg staleOffer handedOff) :
    a'.tsOk = true →
      (txs last.proto).any (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
      TsClockOk (cfgOf secret).clock tolPpm (bytesSent last.proto) mslMs := by
  obtain ⟨_, _, _, -, -, -, -, ⟨-, -, -, -, -, -, -, h8, -⟩, -⟩ := hok
  have hp : proj (entries (last.carried ++ (last.own ++ [Ev.entry (Entry.received x m)]))) =
      last.proto ++ [.received x] := by
    rw [← List.append_assoc]
    show proj (entries (last.log ++ [Ev.entry (Entry.received x m)])) =
      proj (entries last.log) ++ [.received x]
    rw [TcpLayerTopDataRfc.entries_snoc_entry, TcpLayerTopDataRfc.proj_append]
    rfl
  have h8' : a'.tsOk = true →
      (txs (last.proto ++ [.received x])).any
        (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
      TsClockOk (cfgOf secret).clock tolPpm (bytesSent (last.proto ++ [.received x])) mslMs :=
    hp ▸ h8
  exact TcpLayerTopHandshakeSynSentAgreed.tsClockClause_append _ _ h8'

/-- The record `nm` takes a received segment into its last log (a TCB, either past
`Phase.start` or an active-OPEN TCB at `Phase.start`), and that log is read under `a'`:
`hostReads_agreed_swap`, then
`TcpLayerTopDataRfcHostRx.hostReads_snoc_conn_received_of_tcb`. -/
theorem hostReads_snoc_conn_received_swap_of_tcb {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {last : Inc Message} {x : Rx} {m : RecvMore}
    (a' : Agreed)
    (hreads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (hstart : last.start = .fresh ∨ last.start = .listen)
    (hnp : NoProc last.proto)
    (hend : ended last.proto = false)
    (hopen : phase last.agreed last.proto ≠ .start ∨
      listens last.log = false ∧ activeOpen last.log = true)
    (htime : ∀ ev ∈ log, ∀ te, ev.time = some te → te ≤ x.t)
    (hlast_ok : ({ last with agreed := a', own := last.own ++ [.entry (.received x m)] } : Inc Message).Ok
      (ownConfig cfgOf nm) secret tolPpm cfg)
    (hfits : x.seg.header.dstPort = last.pair.localSocket.port ∧
      x.seg.header.srcPort = last.pair.remoteSocket.port ∧
      m.localAddress = last.pair.localSocket.address)
    (hno_reopen_act : x.d.action ≠ .toListen ∧ x.d.action ≠ .reopen)
    (hdispatch : Lookup.Dispatch (held cs log) last.pair x.arrival (.tcb last.pair))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log) :
    HostReads cfgOf secret tolPpm cfg
      (log ++ [.conn nm ⟨some last.pair, none, .entry (.received x m)⟩])
      (fun n => if n = nm then
        init ++ [{ last with agreed := a', own := last.own ++ [.entry (.received x m)] }] else cs n) cookies := by
  have hres : last.start.isResumed = false := by rcases hstart with h | h <;> rw [h] <;> rfl
  have hreo : last.start ≠ .reopened := by rcases hstart with h | h <;> rw [h] <;> decide
  have hsw := hostReads_agreed_swap a' hreads hmem hcs_nm hstart hnp
    (fun _ _ => tsClockClause_of_ok_snoc_received (cfgOf := ownConfig cfgOf nm) last a' x m hlast_ok)
  have hcsn : swapCs cs nm init last a' nm = init ++ [{ last with agreed := a' }] := by
    unfold swapCs; simp
  have hrecs := (hreads.1 nm hmem)
  rw [hcs_nm] at hrecs
  have hreop := incReopens_replace_last (ownConfig cfgOf nm) secret tolPpm last
    { last with agreed := a', own := last.own ++ [.entry (.received x m)] } rfl hreo hres init
    hrecs.2.2.2.1
  have hopen' : phase ({ last with agreed := a' } : Inc Message).agreed
        ({ last with agreed := a' } : Inc Message).proto ≠ .start ∨
      listens ({ last with agreed := a' } : Inc Message).log = false ∧
        activeOpen ({ last with agreed := a' } : Inc Message).log = true := by
    rcases hopen with hph | ⟨hlis, hact⟩
    · left
      show phase a' last.proto ≠ .start
      rw [TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed a' last.agreed hnp]
      exact hph
    · exact Or.inr ⟨hlis, hact⟩
  have step := TcpLayerTopDataRfcHostRx.hostReads_snoc_conn_received_of_tcb
    (last := { last with agreed := a' }) (x := x) (m := m) hsw hmem hcsn hend hopen' htime
    hfits hno_reopen_act hreop
    (by rw [held_swap a' hcs_nm hnp]; exact hdispatch) complete
    (TcpLayerTopFrameHostNoProcAgreed.incOk_snoc_received_of_noProc
      (c := { last with agreed := a' }) hnp hlast_ok)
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

/-- The record `nm` takes a received segment into its last log, and that log is
read under `a'`: `hostReads_agreed_swap`, then
`TcpLayerTopDataRfcHostRx.hostReads_snoc_conn_received`. -/
theorem hostReads_snoc_conn_received_swap {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {last : Inc Message} {x : Rx} {m : RecvMore}
    (a' : Agreed)
    (hreads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (hstart : last.start = .fresh ∨ last.start = .listen)
    (hnp : NoProc last.proto)
    (hend : ended last.proto = false)
    (hph : phase last.agreed last.proto ≠ .start)
    (htime : ∀ ev ∈ log, ∀ te, ev.time = some te → te ≤ x.t)
    (hlast_ok : ({ last with agreed := a', own := last.own ++ [.entry (.received x m)] } : Inc Message).Ok
      (ownConfig cfgOf nm) secret tolPpm cfg)
    (hfits : x.seg.header.dstPort = last.pair.localSocket.port ∧
      x.seg.header.srcPort = last.pair.remoteSocket.port ∧
      m.localAddress = last.pair.localSocket.address)
    (hno_reopen_act : x.d.action ≠ .toListen ∧ x.d.action ≠ .reopen)
    (hdispatch : Lookup.Dispatch (held cs log) last.pair x.arrival (.tcb last.pair))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log) :
    HostReads cfgOf secret tolPpm cfg
      (log ++ [.conn nm ⟨some last.pair, none, .entry (.received x m)⟩])
      (fun n => if n = nm then
        init ++ [{ last with agreed := a', own := last.own ++ [.entry (.received x m)] }] else cs n) cookies :=
  hostReads_snoc_conn_received_swap_of_tcb a' hreads hmem hcs_nm hstart hnp hend (.inl hph)
    htime hlast_ok hfits hno_reopen_act hdispatch complete

#print axioms hostReads_snoc_conn_received_swap

end TcpLayerTopHandshakeHostReadsSwap
