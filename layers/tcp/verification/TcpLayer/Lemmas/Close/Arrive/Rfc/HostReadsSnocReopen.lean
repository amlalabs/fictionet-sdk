import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Rfc.ActiveCloseOfOurFinSeqSomePeerFinSeqNone
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Frame.ToListen

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveRfc

private theorem withPrefix_snoc (p : List Event) (e : Event) :
    withPrefix (p ++ [e]) = withPrefix p ++ [(p, e)] := by
  simpa [withPrefix] using withPrefixAux_snoc [] p e

theorem activeClose_snoc_received (a : Agreed) (p : List Event) (r : Rx) :
    activeClose a (p ++ [.received r]) = activeClose a p := by
  unfold activeClose
  rw [withPrefix_snoc, List.find?_append]
  cases List.find? (fun pe => match pe.2 with | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst | _ => false) (withPrefix p) <;>
    simp

theorem receiveState_finDone_snoc_received (a : Agreed) (p : List Event) (r : Rx)
    {rs : ReceiveState} (hrs : receiveState a p = some rs) (hdone : rs.finDone = true) :
    ∃ rs', receiveState a (p ++ [.received r]) = some rs' ∧
      rs'.next = rs.next ∧ rs'.fin = rs.fin ∧ rs'.finDone = true := by
  unfold receiveState at hrs ⊢
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hrs]
  unfold receiveStep receiveArrival
  have hf : rs.fin.filter (fun _ => true) = rs.fin := by cases rs.fin <;> rfl
  by_cases ht : r.taken = true
  · simp [ht, hdone, hf]
  · have htf : r.taken = false := by cases h0 : r.taken <;> simp [h0] at ht ⊢
    simp [htf, hdone, hf]

/-! ## `twAnchor` across `.received r` -/

theorem twAnchor_snoc_received_enter (a : Agreed) (p : List Event) (r : Rx)
    (hpre : timeWait a p = false) (hpost : timeWait a (p ++ [.received r]) = true) :
    twAnchor a (p ++ [.received r]) = r.t := by
  unfold twAnchor
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [hpre, hpost, Event.time]

theorem twAnchor_snoc_received_stay (a : Agreed) (p : List Event) (r : Rx)
    (hpre : timeWait a p = true) (hpost : timeWait a (p ++ [.received r]) = true) :
    twAnchor a (p ++ [.received r]) =
      if restartsTimeWait a p r then r.t else twAnchor a p := by
  unfold twAnchor
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [hpre, hpost]

/-- An arrival leaves the TIME-WAIT anchor where it was or moves it to the
arrival's time (entering TIME-WAIT, or a restart). -/
theorem twAnchor_snoc_received_cases (a : Agreed) (p : List Event) (r : Rx) :
    twAnchor a (p ++ [.received r]) = r.t ∨ twAnchor a (p ++ [.received r]) = twAnchor a p := by
  unfold twAnchor
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  by_cases h1 : timeWait a (p ++ [.received r]) <;> by_cases h2 : timeWait a p <;>
    by_cases h3 : restartsTimeWait a p r <;> simp [h1, h2, h3, Event.time]

section ReopenHost

variable {Message : Type}

theorem sndState_snoc_received_iss (a : Agreed) (p : List Event) (r : Rx) :
    (sndState a (p ++ [.received r])).iss = (sndState a p).iss := by
  unfold sndState
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold sndStep
  cases h : (withPrefix p).foldl (sndStep a) SndState.init with
  | mk iss una nxt wnd wl1 wl2 =>
    dsimp only
    split_ifs <;> rfl

theorem sndState_singleton_received_iss (a : Agreed) (r : Rx) :
    (sndState a [.received r]).iss = none := by
  have := sndState_snoc_received_iss a [] r
  simpa [sndState, withPrefix, withPrefixAux, SndState.init] using this

/-- `IncReopens` across a `TIME-WAIT` RFC 6191 §2 reopen: appends `x_reop`
(`x_reop.d.action = .reopen`) to `c` and appends fresh `cNew` (`start = .reopened`,
carried settings and the accepted SYN, `own = []`). -/
theorem incReopens_snoc_reopen {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv TcpLayerTopInv.Msg)} {cs : Nat → List (Inc TcpLayerTopInv.Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc TcpLayerTopInv.Msg)} {c : Inc TcpLayerTopInv.Msg} (hcs : cs nm = pre ++ [c])
    {x y : Rx} {m : RecvMore} {aNew : Agreed}
    {offer : Nat → List (Option Bool)} {handed : Bool}
    (ht : ∀ ev ∈ L, ∀ ta, ev.time = some ta → ta ≤ x.t)
    (hx_reop : x.d.action = .reopen)
    (hy_proc : y.d.action = .process)
    (hyt : y.t = x.t) (hyb : y.bytes = x.bytes) (hyarr : y.arrival = x.arrival)
    (hok_c' : (TcpLayerTopRecoverable.extendLast c (.entry (.received x m))).Ok cfgOf secret tolPpm cfg
      offer handed)
    (hok_new : Inc.Ok cfgOf secret tolPpm cfg
      ({
        pair := c.pair,
        start := .reopened,
        agreed := aNew,
        carried := reopenCarried c.log y m,
        own := [] } : Inc TcpLayerTopInv.Msg))
    (htsNew : aNew.tsOk = (x.d.timestampOffer && !x.seg.tsValues.isEmpty)) :
    let c' := TcpLayerTopRecoverable.extendLast c (.entry (.received x m))
    let cNew : Inc TcpLayerTopInv.Msg :=
      { pair := c.pair, start := .reopened, agreed := aNew,
        carried := reopenCarried c.log y m, own := [] }
    IncReopens cfgOf secret tolPpm (pre ++ [c', cNew]) := by
  intro c' cNew
  have hrec := hR.1 nm hnm
  obtain ⟨hfirst, hlink, hpairs, hreop, -, hflat, -, -, hok0⟩ := hrec
  rw [hcs] at hlink hpairs hreop hflat
  obtain ⟨net_c, hnet_c', -, htr_c'⟩ := hok_c'
  have hnet_c : network c.pair = some net_c := hnet_c'
  obtain ⟨net_new, hnet_new, -, htr_new⟩ := hok_new
  have hnet_eq_new : net_new = net_c := by
    have : network c.pair = some net_new := hnet_new
    rw [hnet_c] at this; exact Option.some.inj this.symm
  subst net_new
  have hvu_c' : ValidTraceUntimed cfgOf secret net_c tolPpm c.agreed c'.proto :=
    htr_c'.2.2.2.2.1
  have hvu_new : ValidTraceUntimed cfgOf secret net_c tolPpm aNew cNew.proto :=
    htr_new.2.2.2.2.1
  have hproto_c' : c'.proto = c.proto ++ [.received x] := by
    show proj (entries (c.carried ++ (c.own ++ [.entry (.received x m)]))) = _
    rw [← List.append_assoc, entries_append_local, proj_append_local]
    simp [entries, proj, Entry.event?]; rfl
  have hproto_new : cNew.proto = [.received y] := by
    change proj (entries (reopenCarried c.log y m ++ [])) = _
    rw [List.append_nil, reopenCarried_proj]
  have hpair_reop_tail : IncReopens cfgOf secret tolPpm [c', cNew] := by
    simp only [IncReopens, and_true]
    intro _ net hnet_a
    have hnet_eq : net = net_c := by
      have h0 : network c.pair = some net := hnet_a
      rw [hnet_c] at h0; exact Option.some.inj h0.symm
    subst net
    refine ⟨hvu_c', hvu_new,
      ⟨x, y, [], by rw [hproto_c']; simp, hx_reop, by rw [hproto_new], hyt, hyb, hyarr⟩,
      ?_, ?_, ?_⟩
    · intro iss hiss
      change (sndState cNew.agreed cNew.proto).iss = some iss at hiss
      rw [hproto_new, sndState_singleton_received_iss] at hiss
      cases hiss
    · rintro (⟨z, hzlast, hzact⟩ | ⟨t0, ht0⟩)
      · rw [hproto_new] at hzlast; simp at hzlast; subst hzlast
        rw [hy_proc] at hzact; cases hzact
      · rw [hproto_new] at ht0; simp at ht0
    · intro x0 hx0
      rw [hproto_c'] at hx0
      simp at hx0
      subst hx0
      exact htsNew
  have hpre_time_le : ∀ b ∈ pre, ∀ last, b.proto.getLast? = some last → last.time ≤ x.t := by
    intro b hb last hlast
    have hb_mem : b ∈ cs nm := by rw [hcs]; exact List.mem_append_left _ hb
    have hmem_p : last ∈ b.proto := List.mem_of_getLast? hlast
    obtain ⟨en0, hen0, hpr⟩ := List.mem_filterMap.mp hmem_p
    have hle := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR ht hnm b hb_mem en0 hen0
    cases en0 with
    | sent s _ => simp [Entry.event?] at hpr; subst hpr; exact hle
    | received r _ => simp [Entry.event?] at hpr; subst hpr; exact hle
    | wire w => simp [Entry.event?] at hpr; subst hpr; exact hle
    | user t0 uc => cases uc <;> simp [Entry.event?] at hpr; subst hpr; exact hle
    | _ => simp [Entry.event?] at hpr
  suffices ∀ (before : Option (Conn TcpLayerTopInv.Msg)) (xs : List (Inc TcpLayerTopInv.Msg)),
      (∀ b ∈ xs, b ∈ pre) →
      Linked before ((xs ++ [c]).map Inc.toConn) →
      PairsLinked (xs ++ [c]) →
      IncReopens cfgOf secret tolPpm (xs ++ [c]) →
      IncReopens cfgOf secret tolPpm (xs ++ [c', cNew]) by
    exact this none pre (fun _ h => h) hlink hpairs hreop
  intro before xs
  induction xs generalizing before with
  | nil => intro _ _ _ _; exact hpair_reop_tail
  | cons a rest ih =>
    intro hsub hlk hpl hrp
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, IncReopens] at hrp ⊢
      refine ⟨fun hreop_st net hnet_a => ?_, hpair_reop_tail⟩
      have hpair_eq : c.pair = a.pair := by
        simp only [List.cons_append, List.nil_append, PairsLinked] at hpl
        rcases hpl.1 with h | ⟨h, _⟩
        · exact h
        · rw [show c.start = .reopened from hreop_st] at h; rcases h with h | h <;> cases h
      have hnet_eq : net = net_c := by
        rw [← hpair_eq, hnet_c] at hnet_a; exact Option.some.inj hnet_a.symm
      subst net
      have hres_empty : resumedOwn ([cNew].map Inc.toConn) = [] := by
        simp [resumedOwn, cNew]
      rw [hres_empty]
      obtain ⟨h1, _, ⟨x0, y0, tail0, hx0last, hx0reop, hopen0, hy0t, hy0b, hy0arr⟩, h4, _, hTie⟩ :=
        hrp.1 hreop_st net_c hnet_a
      refine ⟨h1, hvu_c', ⟨x0, y0, tail0 ++ [.received x], hx0last, hx0reop, ?_, hy0t, hy0b, hy0arr⟩,
        ?_, ?_, hTie⟩
      · rw [hproto_c', hopen0, List.cons_append]
      · intro iss hiss'
        change (sndState c.agreed c'.proto).iss = some iss at hiss'
        rw [hproto_c', sndState_snoc_received_iss] at hiss'
        exact h4 iss hiss'
      · rintro (⟨z, hzlast, hzact⟩ | ⟨t0, ht0⟩)
        · rw [hproto_c'] at hzlast; simp at hzlast; subst hzlast
          rw [hx_reop] at hzact; cases hzact
        · rw [hproto_c'] at ht0; simp at ht0
    | cons d ds =>
      cases ds with
      | nil =>
        simp only [List.cons_append, List.nil_append, IncReopens] at hrp ⊢
        refine ⟨fun hd_reop net hnet_a => ?_, ih (some a.toConn)
          (fun b hb => hsub b (List.mem_cons_of_mem _ hb))
          (by simpa [Linked] using hlk.2) (by simpa [PairsLinked] using hpl.2) hrp.2⟩
        have hro0 := hrp.1 hd_reop net hnet_a
        cases hcr : c.start with
        | resumed r0 =>
          have hfol_dc : Follows (some a.toConn) d.toConn c.toConn := by
            simp only [List.cons_append, List.nil_append, List.map_cons, Linked] at hlk
            exact hlk.2.1
          obtain ⟨_, _, hcar_c⟩ := hfol_dc
          simp only [hcr] at hcar_c
        | fresh | listen | reopened =>
          have hcr_is : c.start.isResumed = false := by simp [hcr, Start.isResumed]
          have hcr'_is : c'.start.isResumed = false := hcr_is
          simpa [resumedOwn, hcr_is, hcr'_is] using hro0
      | cons e0 es =>
        simp only [List.cons_append, IncReopens] at hrp ⊢
        refine ⟨?_, ih (some a.toConn)
          (fun b hb => hsub b (List.mem_cons_of_mem _ hb))
          (by simpa [Linked] using hlk.2) (by simpa [PairsLinked] using hpl.2) hrp.2⟩
        intro hd_reop net hnet_a
        have hro0 := hrp.1 hd_reop net hnet_a
        simpa [resumedOwn] using hro0

end ReopenHost

end TcpLayerTopCloseArriveRfc
