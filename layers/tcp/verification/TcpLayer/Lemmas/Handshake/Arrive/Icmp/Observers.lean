import TcpLayer.Lemmas.Handshake.Icmp.Specs.Reading
import TcpLayer.Lemmas.Handshake.Icmp.Specs.FlightAbort
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Upsert
import TcpLayer.Lemmas.Handshake.Icmp.Specs.HostReads
import TcpLayer.Lemmas.RowsInvPlus.Kit
/-! # TcpLayerTopHandshakeArriveIcmp: trace observers after a lone matched .icmp entry -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeSynSentSpecs
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerTopRecoverable
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmp
open TcpLayerScoreboard (ok_inj)

/-! ## A lone matched `.icmp` entry: trace observers -/

theorem proj_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    proj (tr ++ [Entry.icmp t err]) = proj tr := by
  unfold proj; simp [List.filterMap_append, Entry.event?]

theorem reactionEnd_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M)
    {j : Nat} (hj : j < tr.length) :
    reactionEnd (tr ++ [Entry.icmp t err]) j = reactionEnd tr j := by
  unfold reactionEnd
  dsimp only
  rw [List.drop_append_of_le_length (by omega : j + 1 ≤ tr.length)]
  rw [takeWhile_append_false Entry.isReaction (tr.drop (j + 1)) (.icmp t err) rfl]

theorem rtoAtReaction_snoc_icmp {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (err : IcmpError M) {i : Nat} (hi : i < tr.length) :
    rtoAtReaction p a (tr ++ [Entry.icmp t err]) i = rtoAtReaction p a tr i := by
  unfold rtoAtReaction
  rw [reactionEnd_snoc_icmp tr t err hi, take_snoc_le tr _ (reactionEnd_le_length tr hi)]

theorem icmpRangeFilterSnoc {n : Nat} {p : Nat → Bool} (hlast : p n = false) :
    (List.range (n + 1)).filter p = (List.range n).filter p := by
  rw [List.range_succ, List.filter_append]
  simp [hlast]

theorem maxSmssInRange_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M)
    {lo hi : Nat} (hhi : hi < tr.length) :
    maxSmssInRange (tr ++ [Entry.icmp t err]) lo hi = maxSmssInRange tr lo hi := by
  unfold maxSmssInRange
  simp only [List.length_append, List.length_singleton]
  have hfilt :
      (List.range (tr.length + 1)).filter (fun k => decide (lo < k ∧ k ≤ hi)) =
        (List.range tr.length).filter (fun k => decide (lo < k ∧ k ≤ hi)) :=
    icmpRangeFilterSnoc (by simp; omega)
  rw [hfilt]
  congr 1
  apply List.filterMap_congr
  intro k hk
  have hmem := List.mem_filter.mp hk
  have hklt : k < tr.length := List.mem_range.mp hmem.1
  rw [getElem?_snoc_lt hklt]

theorem icmpForallPrefixesSnoc {α : Type} {P : List α × α → Prop} {xs : List α} {e : α}
    (hxs : ∀ pe ∈ prefixes xs, P pe) (he : P (xs, e)) :
    ∀ pe ∈ prefixes (xs ++ [e]), P pe := by
  intro pe hpe
  rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
  rcases hpe with h | rfl
  · exact hxs pe h
  · exact he

theorem lastCall_snoc_icmp {M α : Type} (tr : List (Entry M)) (t : Nat)
    (err : IcmpError M) (f : UserCall → Option α) :
    lastCall (tr ++ [.icmp t err]) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append, List.filterMap_append]
  simp

theorem entries_snoc_icmp {M : Type} (l : List (Ev M)) (t : Nat) (err : IcmpError M) :
    entries (l ++ [.entry (.icmp t err)]) = entries l ++ [.icmp t err] := by
  induction l with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [entries, ih]

theorem listening_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    listening (tr ++ [.icmp t err]) = listening tr := by
  unfold listening
  rw [lastCall_snoc_icmp, proj_snoc_icmp]

theorem listens_snoc_icmp {M : Type} (l : List (Ev M)) (t : Nat) (err : IcmpError M) :
    HostForm.listens (l ++ [.entry (.icmp t err)]) = HostForm.listens l := by
  unfold HostForm.listens
  rw [entries_snoc_icmp, lastCall_snoc_icmp]

theorem connectionLive_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M))
    (reopened : Bool) (t : Nat) (err : IcmpError M) :
    connectionLive a (tr ++ [.icmp t err]) reopened = connectionLive a tr reopened := by
  unfold connectionLive
  rw [proj_snoc_icmp, List.any_append]
  simp [Entry.openCall]

theorem any_closeCall_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    (tr ++ [Entry.icmp t err]).any Entry.closeCall = tr.any Entry.closeCall := by
  rw [List.any_append]; simp [Entry.closeCall]

theorem any_abortCall_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    (tr ++ [Entry.icmp t err]).any Entry.abortCall = tr.any Entry.abortCall := by
  rw [List.any_append]; simp [Entry.abortCall]

theorem congestionNow_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    congestionNow (tr ++ [.icmp t err]) = congestionNow tr := by
  unfold congestionNow
  rw [List.reverse_append, List.filterMap_append]
  simp

theorem dupAcks_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (err : IcmpError M) :
    dupAcks a (tr ++ [.icmp t err]) = dupAcks a tr := by
  unfold dupAcks
  rw [prefixes_snoc, List.foldl_append]
  rfl

theorem inRecovery_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (err : IcmpError M) :
    inRecovery a (tr ++ [.icmp t err]) = inRecovery a tr := by
  unfold inRecovery
  rw [prefixes_snoc, List.foldl_append]
  rfl

theorem lossEpisode_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (err : IcmpError M) :
    lossEpisode a (tr ++ [.icmp t err]) = lossEpisode a tr := by
  unfold lossEpisode
  rw [prefixes_snoc, List.foldl_append]
  rfl

theorem sendStream_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    sendStream (tr ++ [.icmp t err]) = sendStream tr := by
  unfold sendStream
  rw [List.filterMap_append]
  simp

theorem receivedStream_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    receivedStream (tr ++ [.icmp t err]) = receivedStream tr := by
  unfold receivedStream
  rw [List.filterMap_append]
  simp

theorem written_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    written (tr ++ [.icmp t err]) = written tr := by
  unfold written
  rw [sendStream_snoc_icmp]

theorem sentNew_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (err : IcmpError M) :
    sentNew a (tr ++ [.icmp t err]) = sentNew a tr := by
  unfold sentNew
  rw [prefixes_snoc, List.map_append, List.sum_append]
  simp

theorem reducedThisWindow_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (err : IcmpError M) :
    reducedThisWindow a (tr ++ [.icmp t err]) = reducedThisWindow a tr := by
  have hlast : lastReductionOffset a (tr ++ [.icmp t err]) = lastReductionOffset a tr := by
    unfold lastReductionOffset
    rw [prefixes_snoc, List.foldl_append]
    rfl
  unfold reducedThisWindow
  rw [hlast, proj_snoc_icmp, sentNew_snoc_icmp]

theorem sentOnce_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (err : IcmpError M) {i : Nat} (hi : i < tr.length) (s : Tx) :
    sentOnce a (tr ++ [.icmp t err]) i s ↔ sentOnce a tr i s := by
  unfold sentOnce
  constructor
  · intro h j hj hne z m hzj hss y hocc hout
    exact h j (by simp; omega) hne z m (by rwa [getElem?_snoc_lt hj])
      (by rwa [take_snoc_le tr _ (by omega)]) y hocc
      (fun l hl1 hl2 => by
        rw [take_snoc_le tr _ (by omega)]
        exact hout l hl1 hl2)
  · intro h j _ hne z m hzj hss y hocc hout
    have hjlt : j < tr.length := lt_of_getElem?_snoc_ne hzj (by intro h; cases h)
    rw [getElem?_snoc_lt hjlt] at hzj
    rw [take_snoc_le tr _ (by omega)] at hss
    exact h j hjlt hne z m hzj hss y hocc (fun l hl1 hl2 => by
      have := hout l hl1 hl2
      rwa [take_snoc_le tr _ (by omega)] at this)

theorem rtoRecoveryPoint_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (err : IcmpError M) :
    rtoRecoveryPoint a (tr ++ [.icmp t err]) = rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint; rw [prefixes_snoc, List.foldl_append]; rfl

theorem stalledSince_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (err : IcmpError M) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    stalledSince a (tr ++ [.icmp t err]) y = stalledSince a tr y := by
  unfold stalledSince
  rw [prefixes_snoc, List.foldl_append]
  dsimp only [List.foldl]
  rw [proj_snoc_icmp, hout]; rfl

theorem probeTransmissions_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (err : IcmpError M) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    probeTransmissions a (tr ++ [.icmp t err]) y = probeTransmissions a tr y := by
  unfold probeTransmissions
  rw [prefixes_snoc, List.foldl_append]
  dsimp only [List.foldl]
  rw [proj_snoc_icmp, hout]; rfl

theorem lastSend_snoc_icmp {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (err : IcmpError M) (y : UInt32) :
    lastSend p a (tr ++ [.icmp t err]) y = lastSend p a tr y := by
  unfold lastSend; rw [prefixes_snoc, List.foldl_append]; rfl

theorem sameStall_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (err : IcmpError M) (y : UInt32) (k : Nat)
    (hs : sameStall a tr y k tr.length) :
    sameStall a (tr ++ [.icmp t err]) y k (tr ++ [Entry.icmp t err]).length := by
  have hlen : (tr ++ [Entry.icmp t err]).length = tr.length + 1 := by simp
  have hp_ge : ∀ l, tr.length ≤ l → proj ((tr ++ [Entry.icmp t err]).take l) = proj tr := by
    intro l hl
    by_cases h1 : l = tr.length
    · subst h1; rw [take_snoc_le _ _ (Nat.le_refl _), List.take_length]
    · have htk : (tr ++ [Entry.icmp t err]).take l = tr ++ [.icmp t err] :=
        List.take_of_length_le (by simp; omega)
      rw [htk, proj_snoc_icmp]
  have htake_full : proj ((tr ++ [Entry.icmp t err]).take (tr.length + 1)) = proj tr :=
    hp_ge (tr.length + 1) (by omega)
  have htake_old : proj (tr.take tr.length) = proj tr := by rw [List.take_length]
  rcases hs with ⟨hklt, h1, h2⟩
  rw [hlen]
  refine ⟨by omega, fun l hkl hlj => ?_, fun l rx m hkl hlj hget hack hact => ?_⟩
  · rw [htake_full]
    by_cases hlt : l ≤ tr.length
    · rw [take_snoc_le _ _ hlt]
      simpa [htake_old] using h1 l hkl hlt
    · rw [hp_ge l (by omega)]
      simpa [htake_old] using h1 tr.length (by omega) (Nat.le_refl _)
  · have hlt : l < tr.length := lt_of_getElem?_snoc_ne hget (by intro h; cases h)
    rw [getElem?_snoc_lt hlt] at hget
    rw [take_snoc_le _ _ (by omega), take_snoc_le _ _ (by omega)]
    exact h2 l rx m hkl hlt hget hack hact

theorem rtoAfter_snoc_icmp {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    rtoAfter p a (tr ++ [.icmp t err]) = rtoAfter p a tr := by
  unfold rtoAfter
  rw [prefixes_snoc, List.foldl_append]
  dsimp only [List.foldl, rtoStep]
  simp [proj_snoc_icmp]

theorem urgentEndOffset_snoc_icmp {M : Type} (tr : List (Entry M))
    (t : Nat) (err : IcmpError M) :
    urgentEndOffset (tr ++ [.icmp t err]) = urgentEndOffset tr := by
  unfold urgentEndOffset; rw [prefixes_snoc, List.foldl_append]; rfl

theorem sum_range_snoc {M : Type}
    (tr : List (Entry M)) (e1 : Entry M) (i : Nat) (hi : i < tr.length)
    (g1 g2 : Nat → Nat)
    (h1 : g1 tr.length = 0)
    (hagree : ∀ k, k < tr.length → g1 k = g2 k) :
    (((List.range (tr ++ [e1]).length).filter
        (fun k => i < k ∧ k ≤ (tr ++ [e1]).length - 1)).map g1).sum =
    (((List.range tr.length).filter (fun k => i < k ∧ k ≤ tr.length - 1)).map g2).sum := by
  have hlen : (tr ++ [e1]).length = tr.length + 1 := by simp
  rw [hlen, List.range_succ, List.filter_append, List.map_append, List.sum_append]
  have hc1 : decide (i < tr.length ∧ tr.length ≤ tr.length + 1 - 1) = true := by simp; omega
  have htail : (([tr.length].filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1))).map g1).sum = 0 := by
    simp only [List.filter_cons, hc1, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil,
      h1, List.sum_cons, List.sum_nil]
    rfl
  rw [htail, Nat.add_zero]
  have hfeq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1)) =
      (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
    apply List.filter_congr; intro k hk
    have hklt := List.mem_range.mp hk
    simp only [decide_eq_decide]; omega
  rw [hfeq]
  congr 1
  apply List.map_congr_left; intro k hk
  exact hagree k (List.mem_range.mp (List.mem_filter.mp hk).1)

theorem maxSmss_snoc_icmp {M : Type}
    (tr : List (Entry M)) (t : Nat) (err : IcmpError M)
    (i : Nat) (hi : i < tr.length) :
    let tr' := tr ++ [.icmp t err]
    maxSmssInRange tr' i (tr'.length - 1) = maxSmssInRange tr i (tr.length - 1) := by
  dsimp only
  have hlen : (tr ++ [Entry.icmp t err]).length = tr.length + 1 := by simp
  unfold maxSmssInRange
  rw [hlen, List.range_succ, List.filter_append, List.filterMap_append]
  have hc1 : decide (i < tr.length ∧ tr.length ≤ tr.length + 1 - 1) = true := by simp; omega
  simp only [List.filter_cons, hc1, ↓reduceIte, List.filter_nil, List.filterMap_cons,
    List.filterMap_nil, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, List.append_nil]
  have hfeq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1)) =
      (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
    apply List.filter_congr; intro k hk
    have hklt := List.mem_range.mp hk
    simp only [decide_eq_decide]; omega
  rw [hfeq]
  congr 1
  apply List.filterMap_congr; intro k hk
  have hklt := List.mem_range.mp (List.mem_filter.mp hk).1
  rw [getElem?_snoc_lt hklt]

theorem listenCarried_snoc_icmp_of_ne_start {M : Type} (a : Agreed) (xs : List (Ev M))
    (t : Nat) (err : IcmpError M)
    (hne : phase a (proj (entries xs)) ≠ .start) :
    listenCarried a (xs ++ [Ev.entry (Entry.icmp t err)]) = listenCarried a xs := by
  have hp1 : proj (entries (xs ++ [Ev.entry (Entry.icmp t err)])) = proj (entries xs) := by
    rw [entries_snoc_icmp, proj_snoc_icmp]
  have hsp : startPrefix a (xs ++ [Ev.entry (Entry.icmp t err)]) = startPrefix a xs := by
    unfold startPrefix
    have hlen : (xs ++ [Ev.entry (Entry.icmp t err)]).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen, List.range_succ, List.filter_append]
    have hne_b : (phase a (proj (entries xs)) == .start) = false := beq_eq_false_iff_ne.mpr hne
    have hf1 : (phase a (proj (entries ((xs ++ [Ev.entry (Entry.icmp t err)]).take (xs.length + 1)))) == .start) = false := by
      rw [List.take_of_length_le (by simp), hp1, hne_b]
    have hfc : (List.range (xs.length + 1)).filter
        (fun n => phase a (proj (entries ((xs ++ [Ev.entry (Entry.icmp t err)]).take n))) == .start) =
        (List.range (xs.length + 1)).filter
        (fun n => phase a (proj (entries (xs.take n))) == .start) := by
      apply List.filter_congr; intro n hn
      have hle : n ≤ xs.length := Nat.lt_succ_iff.mp (List.mem_range.mp hn)
      rw [List.take_append_of_le_length hle]
    rw [hfc]
    simp only [List.filter_cons, hf1, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
    set flt := (List.range (xs.length + 1)).filter (fun n => phase a (proj (entries (xs.take n))) == .start)
    have hk_le : flt.getLast?.getD 0 ≤ xs.length := by
      cases hgl : flt.getLast? with
      | none => simp
      | some k => exact Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp (List.mem_of_getLast? hgl)).1)
    rw [List.take_append_of_le_length hk_le]
  unfold listenCarried; dsimp only; rw [hsp]
  have hpre_le : (startPrefix a xs).length ≤ xs.length := by unfold startPrefix; simp
  rw [List.drop_append_of_le_length hpre_le, List.filter_append]
  simp

theorem incReopens_snoc_same_proto {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    (init : List (Inc M)) (inc : Inc M) (e1 : Ev M)
    (hproto : ({ inc with own := inc.own ++ [e1] } : Inc M).proto = inc.proto)
    (h : IncReopens cfgOf secret tolPpm (init ++ [inc])) :
    IncReopens cfgOf secret tolPpm (init ++ [{ inc with own := inc.own ++ [e1] }]) := by
  let inc' : Inc M := { inc with own := inc.own ++ [e1] }
  have hres_eq : ∀ rest : List (Conn M),
      proj (entries (resumedOwn (rest ++ [inc'.toConn]))) =
      proj (entries (resumedOwn (rest ++ [inc.toConn]))) := by
    intro rest
    cases rest with
    | nil =>
      cases hs : inc.start with
      | resumed _ =>
        simp only [List.nil_append, resumedOwn, inc', Inc.toConn, hs, Start.isResumed, ↓reduceIte]
        have heq1 : proj (entries (inc.carried ++ (inc.own ++ [e1]))) =
            proj (entries (inc.carried ++ inc.own)) := hproto
        have hcar : proj (entries (inc.carried ++ (inc.own ++ [e1]))) =
            proj (entries inc.carried) ++ proj (entries (inc.own ++ [e1])) := by
          rw [TcpLayerTopRecoverable.entries_append, proj, List.filterMap_append]; rfl
        have hcar2 : proj (entries (inc.carried ++ inc.own)) =
            proj (entries inc.carried) ++ proj (entries inc.own) := by
          rw [TcpLayerTopRecoverable.entries_append, proj, List.filterMap_append]; rfl
        rw [hcar, hcar2] at heq1
        exact List.append_cancel_left heq1
      | _ => simp [resumedOwn, inc', Inc.toConn, hs, Start.isResumed]
    | cons a ds => rfl
  induction init with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, IncReopens] at h ⊢
      refine ⟨fun hre net hnet => ?_, trivial⟩
      simpa [inc', hproto] using h.1 hre net hnet
    | cons b ds =>
      simp only [List.cons_append, IncReopens] at h ⊢
      refine ⟨fun hre net hnet => ?_, ih h.2⟩
      have h0 := h.1 hre net hnet
      rw [List.map_append, List.map_singleton] at h0 ⊢
      simpa [inc', hres_eq (ds.map Inc.toConn)] using h0

theorem smssCap_snoc_icmp {M : Type} (cfg : LocalConfig) (net : Network) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    smssCap cfg net a (tr ++ [.icmp t err]) = smssCap cfg net a tr := by
  have route : routeOptionFloor net (tr ++ [.icmp t err]) = routeOptionFloor net tr := by
    simp [routeOptionFloor, userRoute, returnRoutes, lastCall_append, lastCall, List.filterMap_append]
  unfold smssCap
  rw [proj_snoc_icmp, route]

/-- The native reading is `Quench` only for an IPv4 Source Quench (ICMP type 4). -/
theorem icmp_reading_quench (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (reading : icmp.reading msg v6 = ok .Quench) :
    v6 = false ∧ msg.kind.val = 4 := by
  cases v6 with
  | false =>
    refine ⟨rfl, ?_⟩
    by_contra hk
    have hk' : msg.kind ≠ 4#u8 := fun h => hk (by rw [h]; rfl)
    unfold icmp.reading at reading
    simp only [Bool.false_eq_true, ↓reduceIte, hk'] at reading
    split at reading
    · split at reading
      · iterate 6
          obtain ⟨_, _, reading⟩ := TcpLayerArrive.bind_ok_inv reading
        cases TcpLayerArrive.ok_inj reading
      · split at reading <;> cases TcpLayerArrive.ok_inj reading
    · cases TcpLayerArrive.ok_inj reading
  | true =>
    exfalso
    unfold icmp.reading at reading
    simp only [↓reduceIte] at reading
    split at reading
    · iterate 14
        obtain ⟨_, _, reading⟩ := TcpLayerArrive.bind_ok_inv reading
      cases TcpLayerArrive.ok_inj reading
    · split at reading
      · split at reading <;> cases TcpLayerArrive.ok_inj reading
      · cases TcpLayerArrive.ok_inj reading

end TcpLayerTopHandshakeArriveIcmp
