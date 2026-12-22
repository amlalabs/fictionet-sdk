import StackProofs.Top.Glue.PollEntryLinkConfigNative
import LinkLayer.Top.Form.Station
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Form.Broadcasts
import StackProofs.Top.Glue.PollEntryLinkBroadcastTest
import LinkLayer.Top.Form.Rule
import LinkLayer.Top.Form.Normal
import LinkLayer.Top.Form.Runs
import StackProofs.Top.Glue.PollEntryLinkConfigConflicts
import LinkLayer.Step.Arp.Free

/-! # Live-cache `StateInv` preservation for `Link.set_ipv4_broadcasts` (Lane 10a part 3)

Proves `stateInv_set_ipv4_broadcasts` for arbitrary `s.neighbours_used ≤ 8`:
clearing broadcast-matching neighbour rows, forgetting the neighbour hint,
trimming trailing empty rows, and recomputing `arp_due` preserves `StateInv`
under `withBroadcasts` and `filterBroadcastArp`, and preserves
`ResolutionCapacity`. Also proves `stateInv_set_ipv4_broadcasts_when_disjoint`
for the no-reset case (`filterBroadcastArp c' q = q`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open LinkLayerState LinkLayerArp LinkDriven LinkEffect
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

private def HintValid (s : StackDriven.LinkState) : Prop :=
  s.neighbour_hint.«until» ≠ 0#u64 →
    s.neighbour_hint.at.val < s.neighbours_used.val ∧
    ∃ n, s.neighbours.val[s.neighbour_hint.at.val]? = some n ∧
      n.kept = .Resolved ∧ n.address = s.neighbour_hint.address ∧
      n.link = s.neighbour_hint.link ∧ n.«until» = s.neighbour_hint.«until»

private theorem loopRun_hint_valid
    {cur final : StackDriven.LinkState} {at_ : Usize}
    (r : SetIpv4BroadcastsLoopRun StackEffect.Tx.linkMem cur at_ final)
    (hUsedLe : cur.neighbours_used.val ≤ 8) (hHint : HintValid cur) :
    final.neighbours_used = cur.neighbours_used ∧ HintValid final := by
  induction r with
  | done _ => exact ⟨rfl, hHint⟩
  | @clear cur mid final at_ _ _ sMut sUpd back _ hlt _ _ _ hforget hmut hupd _ _ ih =>
    rw [forget_neighbour_hint_eq, ok.injEq] at hforget
    subst hforget
    have hmutPair : sMut = cur.neighbours.to_slice ∧ back = arrayMutBack cur.neighbours := by
      change ok (cur.neighbours.to_slice, arrayMutBack cur.neighbours) = ok (sMut, back) at hmut
      exact Prod.mk.inj (Library.ok_inj hmut).symm
    obtain ⟨rfl, rfl⟩ := hmutPair
    have hat8 : at_.val < 8 := by have : at_.val < cur.neighbours_used.val := hlt; omega
    have hupdVal : sUpd.val = cur.neighbours.val.set at_.val NO_NEIGHBOUR := by
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec
        (Slice.update_spec cur.neighbours.to_slice at_ NO_NEIGHBOUR
          (by simp [Array.val_to_slice, cur.neighbours.property]; exact hat8))
      cases Library.ok_inj (hv.symm.trans hupd)
      rw [hvv]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
    have hnextArr : (arrayMutBack cur.neighbours sUpd).val = cur.neighbours.val.set at_.val NO_NEIGHBOUR := by
      rw [arrayMutBack_val cur.neighbours sUpd (by rw [hupdVal, List.length_set, cur.neighbours.property]), hupdVal]
    apply ih hUsedLe
    intro hnz
    by_cases hEqAt : cur.neighbour_hint.at = at_
    · exfalso
      have hZero : (forgottenHintLink cur at_).neighbour_hint.«until» = 0#u64 := by
        simp [forgottenHintLink, forgottenHint, hEqAt]
      exact hnz hZero
    · have hKeepHint : (forgottenHintLink cur at_).neighbour_hint = cur.neighbour_hint := by
        simp [forgottenHintLink, forgottenHint, hEqAt]
      have hnz0 : cur.neighbour_hint.«until» ≠ 0#u64 := by rwa [← hKeepHint]
      obtain ⟨hLt, n, hGet, hRes, hAddr, hLink, hUnt⟩ := hHint hnz0
      have hNeVal : at_.val ≠ cur.neighbour_hint.at.val := fun e => hEqAt (UScalar.eq_of_val_eq e.symm)
      refine ⟨by change (forgottenHintLink cur at_).neighbour_hint.at.val < cur.neighbours_used.val; rw [hKeepHint]; exact hLt,
        n, ?_, hRes,
        by change n.address = (forgottenHintLink cur at_).neighbour_hint.address; rw [hKeepHint]; exact hAddr,
        by change n.link = (forgottenHintLink cur at_).neighbour_hint.link; rw [hKeepHint]; exact hLink,
        by change n.«until» = (forgottenHintLink cur at_).neighbour_hint.«until»; rw [hKeepHint]; exact hUnt⟩
      change (arrayMutBack cur.neighbours sUpd).val[(forgottenHintLink cur at_).neighbour_hint.at.val]? = some n
      rw [hKeepHint, hnextArr, List.getElem?_set_ne hNeVal]
      exact hGet
  | keep _ _ _ _ _ _ ih => exact ih hUsedLe hHint

private theorem filter_find?_of_pred_true {α : Type} {p : _root_.Link.Bytes → Bool}
    (xs : List (_root_.Link.Bytes × α)) (k : _root_.Link.Bytes) (hp : p k = true) :
    (xs.filter (fun x => p x.1)).find? (fun e => e.1 == k) = xs.find? (fun e => e.1 == k) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    by_cases hpx : p x.1 = true
    · simp only [List.filter_cons, hpx, ↓reduceIte, List.find?_cons]
      cases hkx : (x.1 == k) <;> simp [ih]
    · have hpf : p x.1 = false := Bool.eq_false_iff.mpr hpx
      have hne : (x.1 == k) = false := by
        cases hkx : (x.1 == k)
        · rfl
        · have heq : x.1 = k := beq_iff_eq.mp hkx
          rw [heq, hp] at hpf; cases hpf
      simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hne]
      exact ih

private theorem filter_filter_of_pred_true {α : Type} {p : _root_.Link.Bytes → Bool}
    (xs : List (_root_.Link.Bytes × α)) (k : _root_.Link.Bytes) (P : _root_.Link.Bytes × α → Prop)
    [DecidablePred P] (hp : p k = true) :
    (xs.filter (fun x => p x.1)).filter (fun e => decide (e.1 = k ∧ P e)) =
      xs.filter (fun e => decide (e.1 = k ∧ P e)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    by_cases hpx : p x.1 = true
    · simp only [List.filter_cons, hpx, ↓reduceIte]
      by_cases hdec : x.1 = k ∧ P x
      · simp only [hdec, ih]
      · simp only [hdec, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
    · have hpf : p x.1 = false := Bool.eq_false_iff.mpr hpx
      have hne : x.1 ≠ k := fun heq => by rw [heq, hp] at hpf; cases hpf
      have hnot : ¬ (x.1 = k ∧ P x) := fun h => hne h.1
      simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte, hnot, decide_false]
      exact ih

private theorem requestSpacing_filter_by_key (p : _root_.Link.Bytes → Bool)
    (xs : List (_root_.Link.Bytes × Nat)) (target : _root_.Link.Bytes)
    (h : _root_.Link.Arp.RequestSpacing ((xs.filter (·.1 = target)).map (·.2))) :
    _root_.Link.Arp.RequestSpacing (((xs.filter (fun x => p x.1)).filter (·.1 = target)).map (·.2)) := by
  by_cases hpt : p target = true
  · have hEq : ∀ ys : List (_root_.Link.Bytes × Nat),
        (ys.filter (fun x => p x.1)).filter (fun e => decide (e.1 = target)) =
        ys.filter (fun e => decide (e.1 = target)) := by
      intro ys
      induction ys with
      | nil => rfl
      | cons x rest ih =>
        by_cases hpx : p x.1 = true
        · simp only [List.filter_cons, hpx, ↓reduceIte]
          by_cases hdec : x.1 = target
          · simp only [hdec, ih]
          · simp only [hdec, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
        · have hpf : p x.1 = false := Bool.eq_false_iff.mpr hpx
          have hne : x.1 ≠ target := fun heq => by rw [heq, hpt] at hpf; cases hpf
          simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte, hne, decide_false]
          exact ih
    rwa [hEq xs]
  · have hpf : p target = false := Bool.eq_false_iff.mpr hpt
    have hNil : (xs.filter (fun x => p x.1)).filter (fun e => decide (e.1 = target)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      have hpx := (List.mem_filter.mp hx).2
      intro heq
      have hxt : x.1 = target := of_decide_eq_true heq
      rw [hxt, hpf] at hpx; cases hpx
    rw [hNil]; exact List.Pairwise.nil

private theorem pendingArpCount_le_of_pointwise {a b : List Neighbour}
    (hlen : a.length = b.length)
    (hpt : ∀ j (hj : j < a.length),
      b[j]'(hlen ▸ hj) = a[j]'hj ∨ b[j]'(hlen ▸ hj) = NO_NEIGHBOUR) :
    b.countP isPendingArp ≤ a.countP isPendingArp := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact Nat.le_refl _
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := Nat.succ.inj hlen
      have htail : ys.countP isPendingArp ≤ xs.countP isPendingArp :=
        ih hlen' fun j hj => hpt (j + 1) (Nat.succ_lt_succ hj)
      have hhead : y = x ∨ y = NO_NEIGHBOUR := hpt 0 (Nat.zero_lt_succ _)
      simp only [List.countP_cons]
      rcases hhead with rfl | rfl
      · omega
      · have hf : isPendingArp NO_NEIGHBOUR = false := by unfold isPendingArp NO_NEIGHBOUR; rfl
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> omega

/-- Live-cache `StateInv` and `ResolutionCapacity` preservation across
`Link.set_ipv4_broadcasts` for arbitrary `s.neighbours_used ≤ 8`, tracking the
updated station broadcasts via `withBroadcasts` and matching cleared ARP
resolution/cooldown rows via `filterBroadcastArp`. -/
theorem stateInv_set_ipv4_broadcasts
    {c : _root_.Link.Calls.Config} {s s' : StackDriven.LinkState}
    {q : _root_.Link.Calls.State} {bs : Slice U32}
    (inv : StateInv c s q)
    (run : Link.set_ipv4_broadcasts StackEffect.Tx.linkMem s bs = ok s') :
    let newBs := (bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4
    let c' := withBroadcasts c newBs
    StateInv c' s' (filterBroadcastArp c' q) ∧ (ResolutionCapacity s → ResolutionCapacity s') := by
  intro newBs c'
  obtain ⟨hKeeps, hnow, _⟩ := link_set_ipv4_broadcasts_keeps_parts run
  obtain ⟨_, _, hAgree0, hUsedLe, hPts, _, hTrimEmpty⟩ :=
    link_set_ipv4_broadcasts_live_exact c.station run
  have hAgree : ArpBroadcastsAgree s' c'.station := hAgree0
  have hNoNbEmpty : NO_NEIGHBOUR.kept = .Empty := by unfold NO_NEIGHBOUR; rfl
  have hNoNbUntil : NO_NEIGHBOUR.«until» = 0#u64 := by unfold NO_NEIGHBOUR; rfl
  have hNoNbAsked : NO_NEIGHBOUR.asked = .Never := by unfold NO_NEIGHBOUR; rfl
  have hElemOrClr : ∀ j (hj : j < 8),
      s'.neighbours.val[j]'(by rw [s'.neighbours.property]; exact hj) =
        s.neighbours.val[j]'(by rw [s.neighbours.property]; exact hj) ∨
      s'.neighbours.val[j]'(by rw [s'.neighbours.property]; exact hj) = NO_NEIGHBOUR := by
    intro j hj
    by_cases hlt : j < s.neighbours_used.val
    · obtain ⟨r, hr, _⟩ := LinkStationSend.ok_of_spec
        (LinkStationSend.broadcast4_spec StackEffect.Tx.linkMem s' s'.ipv4_broadcasts.to_slice rfl
          (s.neighbours.val[j]'(by rw [s.neighbours.property]; exact hj)).address)
      cases r with
      | true => exact Or.inr ((hPts j hj).1 hlt |>.1 hr)
      | false => exact Or.inl ((hPts j hj).1 hlt |>.2 hr)
    · exact Or.inl ((hPts j hj).2 (Nat.le_of_not_lt hlt))
  have hNonEmptyKept : ∀ j (hj : j < 8) (n : Neighbour),
      s'.neighbours.val[j]? = some n → n.kept ≠ .Empty →
      s.neighbours.val[j]? = some n ∧
      isIpv4BroadcastBool c'.station (bytes4 n.address) = false := by
    intro j hj n hget hne
    have hgj : s'.neighbours.val[j]'(by rw [s'.neighbours.property]; exact hj) = n := by
      rw [List.getElem?_eq_getElem (by rw [s'.neighbours.property]; exact hj)] at hget
      exact Option.some.inj hget
    have hSame : s.neighbours.val[j]'(by rw [s.neighbours.property]; exact hj) = n := by
      rcases hElemOrClr j hj with hEq | hClr
      · rw [← hEq, hgj]
      · rw [hClr] at hgj; exact (hne (by rw [← hgj]; exact hNoNbEmpty)).elim
    have hOldGet : s.neighbours.val[j]? = some n := by
      rw [List.getElem?_eq_getElem (by rw [s.neighbours.property]; exact hj), hSame]
    have hLtUsed : j < s.neighbours_used.val := by
      by_contra hge
      exact hne (inv.nb_used_bound.2 j (Nat.le_of_not_lt hge) hj n hOldGet).1
    refine ⟨hOldGet, ?_⟩
    cases hb : isIpv4BroadcastBool c'.station (bytes4 n.address)
    · rfl
    · exfalso
      have hbc : Link.broadcast4 StackEffect.Tx.linkMem s' n.address = ok true := by
        rw [broadcast4_iff_station_isIpv4Broadcast hAgree, hb]
      have hClr := (hPts j hj).1 hLtUsed |>.1 (by rw [hSame]; exact hbc)
      rw [hClr] at hgj; exact hne (by rw [← hgj]; exact hNoNbEmpty)
  have hMemNonEmpty : ∀ n ∈ s'.neighbours.val, n.kept ≠ .Empty →
      n ∈ s.neighbours.val ∧ isIpv4BroadcastBool c'.station (bytes4 n.address) = false := by
    intro n hn hne
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hn
    have hj8 : j < 8 := by rw [s'.neighbours.property] at hj; exact hj
    obtain ⟨hOld, hbf⟩ := hNonEmptyKept j hj8 n (List.getElem?_eq_some_iff.mpr ⟨hj, hget⟩) hne
    exact ⟨List.mem_of_getElem? hOld, hbf⟩
  have hArpDue : s'.addresses_len.val > 0 →
      ∀ n ∈ s'.neighbours.val, n.kept = .Unresolved → n.want = .Yes →
        s'.arp_due.val ≤ activeAt (whenReady n.asked 1000) := by
    obtain ⟨w, hw⟩ := set_ipv4_broadcasts_to_run StackEffect.Tx.linkMem s bs s' run
    obtain ⟨due, hdue, _, hduePos⟩ := next_arp_spec w.afterTrim
    have hDueEq : w.arpDue = due := Library.ok_inj (hw.nextArpCall.symm.trans hdue)
    intro hpos n hn hku hwy
    have hpos' : w.afterTrim.addresses_len.val > 0 := by rw [hw.outEq] at hpos; exact hpos
    have hn' : n ∈ w.afterTrim.neighbours.val := by rw [hw.outEq] at hn; exact hn
    have hres := (hduePos hpos').1 n hn' hku hwy
    rw [hw.outEq, hDueEq]; exact hres
  have hHint : HintValid s' := by
    obtain ⟨w, hw⟩ := set_ipv4_broadcasts_to_run StackEffect.Tx.linkMem s bs s' run
    have hMidHint : HintValid
        { s with ipv4_broadcasts := w.placesBack w.places1, broadcasts_len := w.broadcastsLen } :=
      inv.nb_hint_valid
    obtain ⟨hLoopUsed, hLoopHint⟩ := loopRun_hint_valid hw.loopRun inv.nb_used_bound.1 hMidHint
    have htr := (trim_neighbours_effect StackEffect.Tx.linkMem w.afterLoop w.afterTrim).mp hw.trimCall
    have hOut := hw.outEq
    generalize w.afterTrim = afterTrim at htr hOut
    cases htr with
    | @ok _ _ _ _ =>
      intro hnz
      have hHintEq : s'.neighbour_hint = w.afterLoop.neighbour_hint := by rw [hOut]
      have hNbEq : s'.neighbours = w.afterLoop.neighbours := by rw [hOut]
      obtain ⟨hLtLoop, n, hGet, hRes, hAddr, hLink, hUnt⟩ := hLoopHint (by rwa [← hHintEq])
      have hLtOld : s'.neighbour_hint.at.val < s.neighbours_used.val := by
        rw [hHintEq]; rwa [hLoopUsed] at hLtLoop
      have hAt8 : s'.neighbour_hint.at.val < 8 := Nat.lt_of_lt_of_le hLtOld inv.nb_used_bound.1
      have hGet' : s'.neighbours.val[s'.neighbour_hint.at.val]? = some n := by
        rw [hNbEq, hHintEq]; exact hGet
      have hLtUsed' : s'.neighbour_hint.at.val < s'.neighbours_used.val := by
        by_contra hge
        have hEmp := (hTrimEmpty s'.neighbour_hint.at.val hAt8 (Nat.le_of_not_lt hge) hLtOld).1
        rw [List.getElem?_eq_getElem (by rw [s'.neighbours.property]; exact hAt8), Option.some.injEq] at hGet'
        rw [hGet', hRes] at hEmp; cases hEmp
      exact ⟨hLtUsed', n, hGet', hRes, by simpa [hHintEq] using hAddr,
        by simpa [hHintEq] using hLink, by simpa [hHintEq] using hUnt⟩
  have hMed : s'.medium = s.medium := hKeeps .medium (by decide)
  have hRecLim : s'.receive_limit = s.receive_limit := hKeeps .receiveLimit (by decide)
  have hMtu : s'.device_mtu = s.device_mtu := hKeeps .deviceMtu (by decide)
  have hAddr : s'.address = s.address := hKeeps .address (by decide)
  have hAddrs : s'.addresses = s.addresses := hKeeps .addresses (by decide)
  have hAddrsLen : s'.addresses_len = s.addresses_len := hKeeps .addressesLen (by decide)
  have hKeepMs : s'.keep_ms = s.keep_ms := hKeeps .keepMs (by decide)
  have hUnreach : s'.unreachable_ms = s.unreachable_ms := hKeeps .unreachableMs (by decide)
  have hSerial : s'.resolution_serial = s.resolution_serial := hKeeps .resolutionSerial (by decide)
  have hUpNot : s'.upward_notices = s.upward_notices := hKeeps .upwardNotices (by decide)
  have hOwed : s'.owed = s.owed := hKeeps .owed (by decide)
  have hOwedSt : s'.owed_start = s.owed_start := hKeeps .owedStart (by decide)
  have hOwedLen : s'.owed_len = s.owed_len := hKeeps .owedLen (by decide)
  have hOwedUp : s'.owed_up = s.owed_up := hKeeps .owedUp (by decide)
  have hOwedUpSt : s'.owed_up_start = s.owed_up_start := hKeeps .owedUpStart (by decide)
  have hOwedUpLen : s'.owed_up_len = s.owed_up_len := hKeeps .owedUpLen (by decide)
  have hDue : s'.due = s.due := hKeeps .due (by decide)
  have hDef : s'.deferred = s.deferred := hKeeps .deferred (by decide)
  have hLdef : s'.last_deferral = s.last_deferral := hKeeps .lastDeferral (by decide)
  have hPdef : s'.prior_deferral = s.prior_deferral := hKeeps .priorDeferral (by decide)
  have hNd : s'.nd = s.nd := by
    cases h1 : s.nd; cases h2 : s'.nd
    have hc : s'.nd.cache = s.nd.cache := hKeeps .ndCache (by decide)
    have hr : s'.nd.routers = s.nd.routers := hKeeps .ndRouters (by decide)
    have hd : s'.nd.dests = s.nd.dests := hKeeps .ndDests (by decide)
    have hdn : s'.nd.dest_next = s.nd.dest_next := hKeeps .ndDestNext (by decide)
    have ho : s'.nd.own = s.nd.own := hKeeps .ndOwn (by decide)
    have hol : s'.nd.own_len = s.nd.own_len := hKeeps .ndOwnLen (by decide)
    have hm : s'.nd.link_mtu = s.nd.link_mtu := hKeeps .ndLinkMtu (by decide)
    have hhl : s'.nd.cur_hop_limit = s.nd.cur_hop_limit := hKeeps .ndCurHopLimit (by decide)
    have hbr : s'.nd.base_reachable_ms = s.nd.base_reachable_ms := hKeeps .ndBaseReachableMs (by decide)
    have hrm : s'.nd.reachable_ms = s.nd.reachable_ms := hKeeps .ndReachableMs (by decide)
    have hrt : s'.nd.retrans_ms = s.nd.retrans_ms := hKeeps .ndRetransMs (by decide)
    have hdt : s'.nd.dad_transmits = s.nd.dad_transmits := hKeeps .ndDadTransmits (by decide)
    have hgn : s'.nd.generation = s.nd.generation := hKeeps .ndGeneration (by decide)
    have hnsu : s'.nd.ns_unheld = s.nd.ns_unheld := hKeeps .ndNsUnheld (by decide)
    have hrtold : s'.nd.router_told = s.nd.router_told := hKeeps .ndRouterTold (by decide)
    have hrnxt : s'.nd.router_next = s.nd.router_next := hKeeps .ndRouterNext (by decide)
    have hen : s'.nd.enabled = s.nd.enabled := hKeeps .ndEnabled (by decide)
    have heat : s'.nd.enabled_at = s.nd.enabled_at := hKeeps .ndEnabledAt (by decide)
    have hsol : s'.nd.solicitations = s.nd.solicitations := hKeeps .ndSolicitations (by decide)
    have hsat : s'.nd.solicit_at = s.nd.solicit_at := hKeeps .ndSolicitAt (by decide)
    have hlrs : s'.nd.last_rs = s.nd.last_rs := hKeeps .ndLastRs (by decide)
    have hrsd : s'.nd.rs_delay = s.nd.rs_delay := hKeeps .ndRsDelay (by decide)
    have hrnd : s'.nd.random = s.nd.random := hKeeps .ndRandom (by decide)
    have hnon : s'.nd.nonces = s.nd.nonces := hKeeps .ndNonces (by decide)
    rw [h1, h2] at *
    simp only at hc hr hd hdn ho hol hm hhl hbr hrm hrt hdt hgn hnsu hrtold hrnxt hen heat hsol hsat hlrs hrsd hrnd hnon
    subst hc hr hd hdn ho hol hm hhl hbr hrm hrt hdt hgn hnsu hrtold hrnxt hen heat hsol hsat hlrs hrsd hrnd hnon
    rfl
  refine ⟨{
    medium := by rw [hMed]; exact inv.medium
    receive_limit_eq := by rw [hRecLim]; exact inv.receive_limit_eq
    device_mtu_eq := by rw [hMtu]; exact inv.device_mtu_eq
    station_device_mtu_eq := by rw [hMtu]; exact inv.station_device_mtu_eq
    device_mtu_bounds := by rw [hMtu]; exact inv.device_mtu_bounds
    configured_mtu_bound := inv.configured_mtu_bound
    station_hrd := inv.station_hrd
    station_hw := by rw [hAddr]; exact inv.station_hw
    station_mac := by rw [hAddr]; exact inv.station_mac
    station_active := inv.station_active
    station_promisc := inv.station_promisc
    station_timeout := by rw [hKeepMs]; exact inv.station_timeout
    station_broadcasts := hAgree
    keep_ms_eq := by rw [hKeepMs]; exact inv.keep_ms_eq
    unreachable_eq := by rw [hUnreach]; exact inv.unreachable_eq
    unreachable_pos := by rw [hUnreach]; exact inv.unreachable_pos
    transmits_eq := by rw [hNd]; exact inv.transmits_eq
    dad_one := by rw [hNd]; exact inv.dad_one
    enhancedDad_c := inv.enhancedDad_c
    timerSlack_eq := inv.timerSlack_eq
    bareIp_false := inv.bareIp_false
    maxAddrs4_eq := inv.maxAddrs4_eq
    maxAddrs6_eq := inv.maxAddrs6_eq
    maxRouters_eq := inv.maxRouters_eq
    maxOwedUp_eq := by rw [hUpNot]; exact inv.maxOwedUp_eq
    upward_notices_le := by rw [hUpNot]; exact inv.upward_notices_le
    maxResolutionOwedUp_eq := inv.maxResolutionOwedUp_eq
    supportsLifetimes_eq := inv.supportsLifetimes_eq
    answerOnlyKnownNs_eq := inv.answerOnlyKnownNs_eq
    allowClaimEviction_eq := inv.allowClaimEviction_eq
    clock_eq := by rw [hnow]; exact inv.clock_eq
    addrs4_len := by rw [hAddrsLen]; exact inv.addrs4_len
    addrs4_nodup := by rw [hAddrs, hAddrsLen]; exact inv.addrs4_nodup
    addrs4_eq := by rw [hAddrs, hAddrsLen]; exact inv.addrs4_eq
    nb_nodup := fun i j hi hj hij n1 n2 h1 h2 hne1 hne2 =>
      inv.nb_nodup i j hi hj hij n1 n2 (hNonEmptyKept i hi n1 h1 hne1).1
        (hNonEmptyKept j hj n2 h2 hne2).1 hne1 hne2
    nb_resolved_in_table := fun n hn hres hlt => by
      rw [hnow, hKeepMs] at *
      exact inv.nb_resolved_in_table n (hMemNonEmpty n hn (by rw [hres]; intro hc; cases hc)).1 hres hlt
    table_pro := by rw [hnow]; exact inv.table_pro
    table_nodup := inv.table_nodup
    asked_bound := fun p hp => by
      dsimp only [filterBroadcastArp] at hp
      obtain ⟨hpOld, hpNotBc⟩ := List.mem_filter.mp hp
      have hbf : isIpv4BroadcastBool c'.station p.1 = false := by
        cases h : isIpv4BroadcastBool c'.station p.1
        · rfl
        · simp [h] at hpNotBc
      rcases inv.asked_bound p hpOld with ⟨n, hn, hne, haddr, a, hask, hle⟩ | hge
      · left
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hn
        have hj8 : j < 8 := by rw [s.neighbours.property] at hj; exact hj
        have hn' : s'.neighbours.val[j]'(by rw [s'.neighbours.property]; exact hj8) = n := by
          by_cases hlt : j < s.neighbours_used.val
          · have hbc : Link.broadcast4 StackEffect.Tx.linkMem s' n.address = ok false := by
              rw [broadcast4_iff_station_isIpv4Broadcast hAgree, haddr, hbf]
            exact ((hPts j hj8).1 hlt |>.2 (by rw [hget]; exact hbc)).trans hget
          · exact ((hPts j hj8).2 (Nat.le_of_not_lt hlt)).trans hget
        exact ⟨n, hn' ▸ List.getElem_mem (by rw [s'.neighbours.property]; exact hj8),
          hne, haddr, a, hask, hle⟩
      · exact Or.inr (by rw [hnow]; exact hge)
    asked_spacing := fun target =>
      requestSpacing_filter_by_key (fun x => !isIpv4BroadcastBool c'.station x)
        q.arp.asked target (inv.asked_spacing target)
    nb_asked_le := fun n hn a hask => by
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hn
      have hj8 : j < 8 := by rw [s'.neighbours.property] at hj; exact hj
      rcases hElemOrClr j hj8 with hEq | hClr
      · rw [hnow]
        exact inv.nb_asked_le n (by rw [← hget, hEq]; exact List.getElem_mem (by rw [s.neighbours.property]; exact hj8)) a hask
      · rw [← hget, hClr, hNoNbAsked] at hask; cases hask
    arp_due_bound := hArpDue
    nb_want_unicast := fun n hn hu hw =>
      inv.nb_want_unicast n (hMemNonEmpty n hn (by rw [hu]; intro hc; cases hc)).1 hu hw
    nb_arp_unresolved_wanted := fun n hn hu =>
      inv.nb_arp_unresolved_wanted n (hMemNonEmpty n hn (by rw [hu]; intro hc; cases hc)).1 hu
    nb_arp_attempts := fun row hrow hu => by
      obtain ⟨hOld, hbf⟩ := hMemNonEmpty row hrow (by rw [hu]; intro hc; cases hc)
      obtain ⟨hSent, hPos⟩ := inv.nb_arp_attempts row hOld hu
      refine ⟨hSent, fun hp => ?_⟩
      obtain ⟨hw, last, hBody⟩ := hPos hp
      have hpTrue : (!isIpv4BroadcastBool c'.station (bytes4 row.address)) = true := by simp [hbf]
      have hFindEq := filter_find?_of_pred_true (p := fun x => !isIpv4BroadcastBool c'.station x)
        q.failed4 (bytes4 row.address) hpTrue
      have hFiltEq := filter_filter_of_pred_true (p := fun x => !isIpv4BroadcastBool c'.station x)
        q.arp.unanswered (bytes4 row.address)
        (fun e => ((q.failed4.find? fun x => x.1 == bytes4 row.address).map Prod.snd).getD 0 ≤ e.2)
        hpTrue
      have hListEq :
          ((filterBroadcastArp c' q).arp.unanswered.filter fun entry =>
            decide (entry.1 = bytes4 row.address ∧
              (((filterBroadcastArp c' q).failed4.find? fun e => e.1 == bytes4 row.address).map Prod.snd).getD 0 ≤ entry.2)) =
          (q.arp.unanswered.filter fun entry =>
            decide (entry.1 = bytes4 row.address ∧
              ((q.failed4.find? fun e => e.1 == bytes4 row.address).map Prod.snd).getD 0 ≤ entry.2)) := by
        dsimp only [filterBroadcastArp]
        simp only [hFindEq]
        exact hFiltEq
      refine ⟨hw, last,
        { asked := hBody.asked
          last_attempt := by rw [hListEq]; exact hBody.last_attempt
          sent_le := by rw [hListEq]; exact hBody.sent_le
          expiry_le := fun exp hexp => by
            dsimp only [filterBroadcastArp] at hexp
            exact hBody.expiry_le exp (List.mem_filter.mp hexp).1 }⟩
    nb_arp_waiting := fun row hrow hu => by
      obtain ⟨hOld, _⟩ := hMemNonEmpty row hrow (by rw [hu]; intro hc; cases hc)
      obtain ⟨h1, h2⟩ := inv.nb_arp_waiting row hOld hu
      refine ⟨fun exp hexp => by
          dsimp only [filterBroadcastArp] at hexp
          rw [hnow]; exact h1 exp (List.mem_filter.mp hexp).1,
        fun hp entry hent hspa => by rw [hnow, hKeepMs]; exact h2 hp entry hent hspa⟩
    nb_arp_cooldown := fun address expiry hlt => by
      have hltOld : s.now.val < expiry := by rwa [hnow] at hlt
      cases hb : isIpv4BroadcastBool c'.station (bytes4 address) with
      | true =>
        constructor
        · intro hmem
          dsimp only [filterBroadcastArp] at hmem
          have hf := (List.mem_filter.mp hmem).2
          simp [hb] at hf
        · rintro ⟨row, hrow, _, haddr, huntil⟩
          exfalso
          obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hrow
          have hj8 : j < 8 := by rw [s'.neighbours.property] at hj; exact hj
          have hbc : Link.broadcast4 StackEffect.Tx.linkMem s' address = ok true := by
            rw [broadcast4_iff_station_isIpv4Broadcast hAgree, hb]
          by_cases hltUsed : j < s.neighbours_used.val
          · obtain ⟨r, hr, _⟩ := LinkStationSend.ok_of_spec
              (LinkStationSend.broadcast4_spec StackEffect.Tx.linkMem s' s'.ipv4_broadcasts.to_slice rfl
                (s.neighbours.val[j]'(by rw [s.neighbours.property]; exact hj8)).address)
            cases r with
            | true =>
              have hClr := (hPts j hj8).1 hltUsed |>.1 hr
              rw [hClr] at hget
              have h0 : row.«until».val = 0 := by rw [← hget, hNoNbUntil]; rfl
              omega
            | false =>
              have hKept := (hPts j hj8).1 hltUsed |>.2 hr
              have hOldAddr : (s.neighbours.val[j]'(by rw [s.neighbours.property]; exact hj8)).address = address := by
                rw [← hKept, hget, haddr]
              rw [hOldAddr] at hr; exact Bool.noConfusion (Library.ok_inj (hr.symm.trans hbc))
          · have hKept := (hPts j hj8).2 (Nat.le_of_not_lt hltUsed)
            have hOld : s.neighbours.val[j]? = some row := by
              rw [List.getElem?_eq_getElem (by rw [s.neighbours.property]; exact hj8), ← hKept, hget]
            have h0 := (inv.nb_used_bound.2 j (Nat.le_of_not_lt hltUsed) hj8 row hOld).2
            have hv0 : row.«until».val = 0 := by rw [h0]; rfl
            omega
      | false =>
        have hbcF : Link.broadcast4 StackEffect.Tx.linkMem s' address = ok false := by
          rw [broadcast4_iff_station_isIpv4Broadcast hAgree, hb]
        have hMemF : (bytes4 address, expiry) ∈ (filterBroadcastArp c' q).failed4 ↔
            (bytes4 address, expiry) ∈ q.failed4 := by
          simp [filterBroadcastArp, hb]
        rw [hMemF, inv.nb_arp_cooldown address expiry hltOld]
        constructor
        · rintro ⟨row, hrow, hemp, haddr, huntil⟩
          obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hrow
          have hj8 : j < 8 := by rw [s.neighbours.property] at hj; exact hj
          have hSame : s'.neighbours.val[j]'(by rw [s'.neighbours.property]; exact hj8) = row := by
            by_cases hltUsed : j < s.neighbours_used.val
            · exact ((hPts j hj8).1 hltUsed |>.2 (by rw [hget, haddr]; exact hbcF)).trans hget
            · exact ((hPts j hj8).2 (Nat.le_of_not_lt hltUsed)).trans hget
          exact ⟨row, hSame ▸ List.getElem_mem (by rw [s'.neighbours.property]; exact hj8), hemp, haddr, huntil⟩
        · rintro ⟨row, hrow, hemp, haddr, huntil⟩
          obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hrow
          have hj8 : j < 8 := by rw [s'.neighbours.property] at hj; exact hj
          rcases hElemOrClr j hj8 with hEq | hClr
          · exact ⟨row, by rw [← hget, hEq]; exact List.getElem_mem (by rw [s.neighbours.property]; exact hj8),
              hemp, haddr, huntil⟩
          · rw [hClr] at hget
            have h0 : row.«until».val = 0 := by rw [← hget, hNoNbUntil]; rfl
            omega
    nb_used_bound := ⟨Nat.le_trans hUsedLe inv.nb_used_bound.1, fun j hlo hj8 n hget => by
      have hgj : s'.neighbours.val[j]'(by rw [s'.neighbours.property]; exact hj8) = n := by
        rw [List.getElem?_eq_getElem (by rw [s'.neighbours.property]; exact hj8)] at hget
        exact Option.some.inj hget
      by_cases hltOld : j < s.neighbours_used.val
      · simpa [hgj] using hTrimEmpty j hj8 hlo hltOld
      · have hSame := (hPts j hj8).2 (Nat.le_of_not_lt hltOld)
        exact inv.nb_used_bound.2 j (Nat.le_of_not_lt hltOld) hj8 n
          (by rw [List.getElem?_eq_getElem (by rw [s.neighbours.property]; exact hj8), ← hSame, hgj])⟩
    nb_hint_valid := hHint
    owed_start_lt := by rw [hOwedSt]; exact inv.owed_start_lt
    owed_len_le := by rw [hOwedLen]; exact inv.owed_len_le
    deferred_le := by rw [hDef, hnow]; exact inv.deferred_le
    deferred_last := by rw [hDef, hLdef]; exact inv.deferred_last
    last_deferral_le := by rw [hLdef, hnow]; exact inv.last_deferral_le
    prior_deferral_lt := by rw [hPdef, hLdef]; exact inv.prior_deferral_lt
    deferrals_rel := by rw [hnow, hLdef, hPdef]; exact inv.deferrals_rel
    deferred_now_fresh := by
      rw [hLdef, hnow, hOwed, hOwedSt, hOwedLen]
      intro hl out hout t0 ht0
      rcases inv.deferred_now_fresh hl out hout t0 ht0 with h1 | h2
      · exact Or.inl h1
      · right; simpa [LinkEffect.deferredBefore, hLdef, hPdef] using h2
    owed_arp_rel := by rw [hAddr, hOwed, hOwedSt, hOwedLen]; exact inv.owed_arp_rel
    owed_nd_rel := by
      obtain ⟨dropped, live, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
      refine ⟨dropped, live, hperm, by rw [hnow]; exact hdrop, ?_⟩
      rw [hAddr, hOwed, hOwedSt, hOwedLen]
      exact hlive
    owed_up_start_lt := by rw [hOwedUpSt]; exact inv.owed_up_start_lt
    owed_up_len_le := by rw [hOwedUpLen]; exact inv.owed_up_len_le
    owed_up_eq := by rw [hOwedUp, hOwedUpSt, hOwedUpLen]; exact inv.owed_up_eq
    ipv6_enabled := inv.ipv6_enabled
    own_len_le := by rw [hNd]; exact inv.own_len_le
    own_nonzero := by rw [hNd]; exact inv.own_nonzero
    own_nodup := by rw [hNd]; exact inv.own_nodup
    own_eq := by rw [hNd]; exact inv.own_eq
    dups_mem := by rw [hNd]; exact inv.dups_mem
    dups_false := inv.dups_false
    own_dad_inv := by rw [hnow, hNd]; exact inv.own_dad_inv
    own_refused_inv := by rw [hnow, hNd]; exact inv.own_refused_inv
    own_nonce_inv := by rw [hNd]; exact inv.own_nonce_inv
    resolution_serial_eq := by rw [hSerial]; exact inv.resolution_serial_eq
    resolution_serial_nonzero := by rw [hSerial]; exact inv.resolution_serial_nonzero
    cache_tokens := by rw [hNd]; exact inv.cache_tokens
    active_count_le := by rw [hNd]; exact inv.active_count_le
    cache_nodup := by rw [hNd]; exact inv.cache_nodup
    cache_nonmcast := by rw [hNd]; exact inv.cache_nonmcast
    cache_eq := by rw [hNd]; exact inv.cache_eq
    cache_fields := by rw [hnow, hNd]; exact inv.cache_fields
    cache_failed := by rw [hNd]; exact inv.cache_failed
    nd_cooldown := by rw [hnow, hNd]; exact inv.nd_cooldown
    owedNs_perm := by rw [hNd]; exact inv.owedNs_perm
    nsTimes_bound := by rw [hNd]; exact inv.nsTimes_bound
    ns_unheld_le := by rw [hnow, hNd]; exact inv.ns_unheld_le
    cache_spaced_le_since := by rw [hNd]; exact inv.cache_spaced_le_since
    retransChangedAt_le := by rw [hnow]; exact inv.retransChangedAt_le
    routers_nodup := by rw [hNd]; exact inv.routers_nodup
    routers_eq := by rw [hNd]; exact inv.routers_eq
    routers_fields := by rw [hnow, hNd]; exact inv.routers_fields
    router_told := by rw [hNd]; exact inv.router_told
    router_places := by rw [hNd]; exact inv.router_places
    router_next := by rw [hNd]; exact inv.router_next
    dests_nodup := by rw [hNd]; exact inv.dests_nodup
    dests_nonmcast := by rw [hNd]; exact inv.dests_nonmcast
    dest_next_lt := by rw [hNd]; exact inv.dest_next_lt
    dests_eq := by rw [hNd]; exact inv.dests_eq
    vars_eq := by rw [hNd]; exact inv.vars_eq
    mtu_bounds := by rw [hMtu, hNd]; exact inv.mtu_bounds
    retrans_bounds := by rw [hNd]; exact inv.retrans_bounds
    reachable_bounds := by rw [hNd]; exact inv.reachable_bounds
    enabled_eq := by rw [hNd]; exact inv.enabled_eq
    enabled_inv := by rw [hnow, hNd]; exact inv.enabled_inv
    rs_len := by rw [hnow, hNd]; exact inv.rs_len
    rs_last := by rw [hnow, hNd]; exact inv.rs_last
    rs_solicit_at := by rw [hNd]; exact inv.rs_solicit_at
    due_bound := by unfold dueBound; rw [hDue, hNd]; exact inv.due_bound
    random := by rw [hNd]; exact inv.random
    nonces := by rw [hNd]; exact inv.nonces }, ?_⟩
  intro hCap
  unfold ResolutionCapacity pendingNdCount at hCap ⊢
  rw [hOwedUpLen, hNd]
  have hArpLe : pendingArpCount s' ≤ pendingArpCount s := by
    unfold pendingArpCount
    exact pendingArpCount_le_of_pointwise (by rw [s.neighbours.property, s'.neighbours.property])
      (fun j hj => hElemOrClr j (by rw [s.neighbours.property] at hj; exact hj))
  omega

/-- Specialization of `stateInv_set_ipv4_broadcasts` when no ARP request/cooldown
entry matches the new broadcast list: `q` is literally unchanged. -/
theorem stateInv_set_ipv4_broadcasts_when_disjoint
    {c : _root_.Link.Calls.Config} {s s' : StackDriven.LinkState}
    {q : _root_.Link.Calls.State} {bs : Slice U32}
    (inv : StateInv c s q)
    (run : Link.set_ipv4_broadcasts StackEffect.Tx.linkMem s bs = ok s')
    (hAsked : ∀ p ∈ q.arp.asked, ¬ (withBroadcasts c ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4)).station.isIpv4Broadcast p.1)
    (hUnans : ∀ p ∈ q.arp.unanswered, ¬ (withBroadcasts c ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4)).station.isIpv4Broadcast p.1)
    (hFail : ∀ p ∈ q.failed4, ¬ (withBroadcasts c ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4)).station.isIpv4Broadcast p.1) :
    StateInv (withBroadcasts c ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4)) s' q := by
  have h := (stateInv_set_ipv4_broadcasts inv run).1
  rwa [filterBroadcastArp_eq_self hAsked hUnans hFail] at h

#print axioms stateInv_set_ipv4_broadcasts
#print axioms stateInv_set_ipv4_broadcasts_when_disjoint

end StackGlue.Poll
