import StackProofs.Top.Glue.PollEntryTcpEventMtuSpec
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.StatusSet.Times
import TcpLayer.Inv.TopInv.SynAckHeld
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp

/-! Shared fresh-OPEN frame helpers for `TcpEventMtuOpenRel`:
- `mtuHostReads_clean`: normalizes `cs` outside `names log`.
- `mtu_fresh_name_handoff_frame`: preserves handoff invariants across a fresh open.
- `rowMatchesInc_snoc_fresh_other` / `_back`: preserves `RowMatchesInc` on unaffected rows.
- `fresh_open_hostQueueInv`, `fresh_open_dynamicClockInv`, `fresh_open_notBefore_due`:
  reusable state-invariant steps for both active and passive fresh OPENs. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp fictionet_stack
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace StackGlue.Poll

section FreshOpenHelpers

variable {M Bf Rn Rw Ow : Type}

/-- Normalize a `MtuHostReads` witness outside `names log` without changing any named
record's incarnations or per-incarnation opening MTUs. -/
theorem mtuHostReads_clean {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {incMtu : Nat → Nat → U32} {evMtu : Nat → U32}
    {log : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hreads : MtuHostReads receiveBytes key cookieKey incMtu evMtu log cs) :
    MtuHostReads receiveBytes key cookieKey incMtu evMtu log
      (fun n => if n ∈ names log then cs n else []) := by
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, htoL, hpw, oldHandoffs, oldCookies⟩ := hreads
  set cs' : Nat → List (Inc Msg) := fun n => if n ∈ names log then cs n else []
  have hrec_mem : ∀ k n, n ∈ names log → recordAt cs' (log.take k) n = recordAt cs (log.take k) n := by
    intro k n hn; simp [recordAt, cs', hn]
  have hrec_nmem : ∀ k n, n ∉ names log → recordAt cs' (log.take k) n = ⟨[], []⟩ := by
    intro k n hn; simp [recordAt, stateOf, current, cs', hn]
  have hheld : ∀ k, held cs' (log.take k) = held cs (log.take k) := by
    intro k; unfold held; congr 1
    · apply List.flatMap_congr; intro n hn
      rw [hrec_mem k n (TcpLayerTopHandshakeHostLog.mem_names_take hn)]
    · apply List.flatMap_congr; intro n hn
      rw [hrec_mem k n (TcpLayerTopHandshakeHostLog.mem_names_take hn)]
  have keptName (nm : Nat) (named : nm ∈ names log) : cs' nm = cs nm := ite_eq_left named
  have handoffs : HandOffsOk log cs' := by
    intro i nm x t atClose closes
    obtain ⟨c, evs, currentRead, waiting, successor⟩ := oldHandoffs i nm x t atClose closes
    refine ⟨c, evs, by rwa [keptName nm (mem_names_of_conn_mem (List.mem_of_getElem? atClose))], by rwa [hheld], fun present => ?_⟩
    obtain ⟨next, tag, r, m, different, atReceive, receives, pair, time, fresh, floor⟩ := successor present
    exact ⟨next, tag, r, m, different, atReceive, receives, pair, time, fresh,
      by rwa [keptName next (mem_names_of_conn_mem (List.mem_of_getElem? atReceive))]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hpw, handoffs,
    TcpLayerCookie.cookieOpensOk_congr oldCookies
      (fun i _ n named => hrec_mem i n (TcpLayerTopHandshakeHostLog.mem_names_take named))⟩
  · intro nm hnm
    have unchanged := keptName nm hnm
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hrecs nm hnm
    refine ⟨by rwa [unchanged], by rwa [unchanged], by rwa [unchanged], by rwa [unchanged],
      by rwa [unchanged], by rwa [unchanged], h7, by rwa [unchanged], fun idx c hget => ?_⟩
    rw [unchanged] at hget
    have hc := h9 idx c hget
    have hstale_eq : hostStaleOffer log cs' nm c = hostStaleOffer log cs nm c := by
      funext j
      exact hostStaleOffer_congr unchanged (fun i _ recordId named => by
        have same := keptName recordId (TcpLayerTopHandshakeHostLog.mem_names_take named)
        exact ⟨congrArg (·.listening) (hrec_mem i recordId (TcpLayerTopHandshakeHostLog.mem_names_take named)),
          by simp only [tsForNewAt, same]⟩)
    have hhand_eq : hostHandedOff log cs' nm c = hostHandedOff log cs nm c := by
      have exactRead := hostHandedOff_append_same (suf := []) unchanged
        (fun _ _ _ _ _ _ _ atReceive => by
          rw [List.append_nil] at atReceive; exact (List.getElem?_eq_some_iff.mp atReceive).1)
        (fun _ donor _ _ _ atClose _ => by rw [keptName donor (mem_names_of_conn_mem (List.mem_of_getElem? atClose))])
        (fun i _ recordId named =>
          congrArg (·.listening) (hrec_mem i recordId (TcpLayerTopHandshakeHostLog.mem_names_take named)))
        c (by rw [unchanged]; exact List.mem_of_getElem? hget)
      simpa only [List.append_nil] using exactRead
    rw [hstale_eq, hhand_eq]; exact hc
  · intro i e hi
    have hev0 := hev_all i e hi
    cases e with
    | conn nm x =>
      have hmem := mem_names_of_conn_mem (List.mem_of_getElem? hi)
      rcases x with ⟨xp, xo, xev⟩
      unfold EvOk at hev0 ⊢; dsimp only at hev0 ⊢
      cases xev with
      | entry ent =>
        cases ent with
        | received r m =>
          cases xp with
          | none => exact hev0
          | some p =>
            obtain ⟨w, hd, hh, hl⟩ := hev0
            refine ⟨w, by rwa [hheld], ?_, hl⟩
            cases w with
            | tcb q => unfold Holds at hh ⊢; rwa [hrec_mem i nm hmem]
            | listen l => unfold Holds at hh ⊢; rwa [hrec_mem i nm hmem]
            | _ => exact hh
        | icmp t ie =>
          obtain ⟨p, h1, h2, hh, h3⟩ := hev0
          exact ⟨p, h1, h2, by unfold Holds at hh ⊢; rwa [hrec_mem i nm hmem], h3⟩
        | wire event =>
          cases event with
          | closed t cause =>
            cases cause with
            | hardIcmp passive => simpa only [HardIcmpCloseOk, cs', hmem, ↓reduceIte] using hev0
            | _ => trivial
          | _ => trivial
        | _ => exact hev0
      | dropped _ _ _ =>
        cases xp with
        | none => exact hev0
        | some p => unfold Holds at hev0 ⊢; rwa [hrec_mem i nm hmem]
      | reset _ _ _ =>
        cases xp with
        | none => exact hev0
        | some p => unfold Holds at hev0 ⊢; rwa [hrec_mem i nm hmem]
      | rebuilt _ => exact hev0
    | closed t a r => unfold EvOk at hev0 ⊢; rwa [hheld]
    | listen t nm a r =>
      unfold EvOk at hev0 ⊢
      obtain ⟨h1, h2, h3, l, hd, hh, hok⟩ := hev0
      have hmem : nm ∈ names log := by
        apply TcpLayerTopHandshakeHostLog.mem_names_take (i := i)
        unfold Holds recordAt stateOf at hh
        cases hc : current (cs nm) (subLog nm (log.take i)).length with
        | none => rw [hc] at hh; simp at hh
        | some p =>
          rcases p with ⟨c, lv⟩; rw [hc] at hh; dsimp only at hh
          split at hh
          · simp at hh
          · split at hh
            · cases haw : awaitsAt nm (log.take i) with
              | none =>
                rw [haw] at hh; split at hh
                · simp at hh
                · split at hh <;> simp at hh
              | some w => exact TcpLayerTopHandshakeHostLog.mem_names_of_awaitsAt_some haw
            · simp at hh
      refine ⟨h1, h2, h3, l, by rwa [hheld], by unfold Holds at hh ⊢; rwa [hrec_mem i nm hmem], ?_⟩
      simpa only [tsForNewAt, cs', hmem, ↓reduceIte] using hok
    | ignored t a => unfold EvOk at hev0 ⊢; rwa [hheld]
    | discarded _ _ _ _ _ => exact hev0
    | refused _ _ _ _ => exact hev0
    | cookie t a r =>
      unfold EvOk at hev0 ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hev0
      have hk : kept cs' (log.take i) = kept cs (log.take i) :=
        TcpLayerCookie.kept_eq_of_current (fun n named => by
          rw [keptName n (TcpLayerTopHandshakeHostLog.mem_names_take named)])
      exact ⟨h1, h2, h3, h4, by rwa [hheld], by rwa [hheld], by rwa [hk], h8⟩
    | cookieHeld t a =>
      unfold EvOk at hev0 ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hev0
      have hk : kept cs' (log.take i) = kept cs (log.take i) :=
        TcpLayerCookie.kept_eq_of_current (fun n named => by
          rw [keptName n (TcpLayerTopHandshakeHostLog.mem_names_take named)])
      exact ⟨h1, h2, h3, by rwa [hheld], by rwa [hheld], by rwa [hk], h7⟩
    | dropped t a cause =>
      cases cause
      unfold EvOk at hev0 ⊢
      have hk : kept cs' (log.take i) = kept cs (log.take i) :=
        TcpLayerCookie.kept_eq_of_current (fun n named => by
          rw [keptName n (TcpLayerTopHandshakeHostLog.mem_names_take named)])
      rwa [hheld, hk]
  · refine ⟨hopen_ok.1, fun i t0 l la hi => ?_⟩
    obtain ⟨nm, hnm, c, evs, hcur, hend, hns, hnr, hdisj⟩ := hopen_ok.2 i t0 l la hi
    have hmem : nm ∈ names log := TcpLayerTopHandshakeHostLog.mem_names_take hnm
    exact ⟨nm, hnm, c, evs, by simp only [cs', hmem, ↓reduceIte]; exact hcur, hend, hns, hnr, hdisj⟩
  · intro i nm₁ nm₂ p hne hp1
    by_cases h1 : nm₁ ∈ names log
    · rw [hrec_mem i nm₁ h1] at hp1
      by_cases h2 : nm₂ ∈ names log
      · rw [hrec_mem i nm₂ h2]; exact huniq_all i nm₁ nm₂ p hne hp1
      · rw [hrec_nmem i nm₂ h2]; simp
    · rw [hrec_nmem i nm₁ h1] at hp1; simp at hp1
  · intro i nm x t0 l b r p hi hx hp nm' hne
    have hmem := mem_names_of_conn_mem (List.mem_of_getElem? hi)
    simp only [cs', hmem, ↓reduceIte] at hp
    by_cases h2 : nm' ∈ names log
    · rw [hrec_mem i nm' h2]; exact hact_all i nm x t0 l b r p hi hx hp nm' hne
    · rw [hrec_nmem i nm' h2]; simp
  · exact TcpLayerTopFrameToListen.toListenOk_same htoL (fun _ hn => hn)
      (fun n hn => by simp only [cs', hn, ↓reduceIte])

theorem mtu_fresh_name_handoff_frame {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {incMtu incMtu' : Nat → Nat → U32}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm : Nat} {tg : Tagged Msg}
    (h : MtuRowsInv mem laws config key incMtu s cs l)
    (fresh : nm ∉ names (toHostLog l))
    (grown : toHostLog l' = toHostLog l ++ [.conn nm tg])
    (ordinary : ∀ t, tg.ev ≠ .entry (.wire (.closed t .handOff)))
    (same : ∀ n ∈ names (toHostLog l), cs' n = cs n)
    (activeBack : ∀ j row inc, MtuActiveRowInc incMtu' mem laws s' cs' l' j row inc →
      (slotRecordId j row = nm ∧ row.reopen.from_tw = false) ∨
      MtuActiveRowInc incMtu mem laws s cs l j row inc) :
    TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l') ∧
    (∀ j row inc, MtuActiveRowInc incMtu' mem laws s' cs' l' j row inc →
      row.reopen.from_tw = true →
      hostHandedOff (toHostLog l') cs' (slotRecordId j row) inc = true) ∧
    (∀ k twNm x t at_ row inc y,
      MtuActiveRowInc incMtu' mem laws s' cs' l' at_ row inc →
      (toHostLog l')[k]? = some (.conn twNm x) →
      x.ev = .entry (.wire (.closed t .handOff)) →
      k + 1 < (toHostLog l').length →
      (toHostLog l')[k + 1]? = some (.conn (slotRecordId at_ row) y) →
      incAt (cs' (slotRecordId at_ row))
        (subLog (slotRecordId at_ row) ((toHostLog l').take (k + 1))).length = some inc →
      (sndState inc.agreed inc.proto).iss = none →
      ∃ twC twEvs,
        current (cs' twNm) (subLog twNm ((toHostLog l').take k)).length = some (twC, twEvs) ∧
        row.reopen.from_tw = true ∧
        UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296) =
          (sndState twC.agreed (proj (entries twEvs))).nxt - 1) := by
  have noHandoff : ∀ n x t, HostEv.conn n x ∈ ([.conn nm tg] : List (HostEv Msg)) →
      x.ev ≠ .entry (.wire (.closed t .handOff)) := by
    intro n x t listed
    obtain ⟨_, rfl⟩ := HostEv.conn.inj (List.mem_singleton.mp listed)
    exact ordinary t
  refine ⟨grown.symm ▸ TcpLayerTopFrameToListen.handOffsComplete_snoc_conn_ne h.handOffs_complete ordinary, ?_, ?_⟩
  · intro j row inc active reopened
    rcases activeBack j row inc active with ⟨_, clear⟩ | old
    · rw [clear] at reopened; cases reopened
    · have records := same _ old.2.2.2.in_names
      rw [grown, hostHandedOff_append_same records
        (fun i donor x t _ got closed _ =>
          TcpLayerTopFrameToListen.handOffRecipient_in_prefix h.handOffs_complete noHandoff i donor x t got closed)
        (fun i donor x t _ got _ => by rw [same _ (mem_names_of_conn_mem (List.mem_of_getElem? got))])
        (fun i _ n member => by unfold recordAt; rw [same _ (TcpLayerTopHandshakeHostLog.mem_names_take member)])
        inc (by rw [records]; exact List.mem_of_getLast? old.2.2.1)]
      exact h.handoff_recipient j row inc old reopened
  · intro i donor x t j row inc y active close closed _ paired chosen unsent
    rw [grown] at close paired chosen ⊢
    have nextBefore := TcpLayerTopFrameToListen.handOffRecipient_in_prefix
      h.handOffs_complete noHandoff i donor x t close closed
    have before : i < (toHostLog l).length := by omega
    rw [List.getElem?_append_left before] at close
    rw [List.getElem?_append_left nextBefore] at paired
    rw [List.take_append_of_le_length (Nat.le_of_lt nextBefore)] at chosen
    rcases activeBack j row inc active with ⟨nameEq, _⟩ | old
    · rw [nameEq] at paired
      exact (fresh (mem_names_of_conn_mem (List.mem_of_getElem? paired))).elim
    · rw [same _ old.2.2.2.in_names] at chosen
      rw [List.take_append_of_le_length (Nat.le_of_lt before),
        same _ (mem_names_of_conn_mem (List.mem_of_getElem? close))]
      exact h.handoff_isn_floor i donor x t j row inc y old close closed nextBefore paired chosen unsent

theorem rowMatchesInc_snoc_fresh_other {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {m : U32} {l : List (CallsEv Msg)} {ev : CallsEv Msg}
    {nm n : Nat} {tg : Tagged Msg} {r0 : conn.Conn Bf Rn} {c0 : Inc Msg}
    (hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [.conn nm tg])
    (hne : n ≠ nm)
    (hm : RowMatchesInc m (bufLaw laws) (runsLaw laws) l n r0 c0) :
    RowMatchesInc m (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 :=
  { hm with
    in_names := by
      rw [hthl, TcpLayerTopHandshakeHostLog.names_append]; exact List.mem_append_left _ hm.in_names
    listen_sync := fun hl => by
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
      exact ⟨a1, a2, a3, by rw [hthl, TcpLayerTopHandshakeHostLog.awaitsAt_snoc_ne (Ne.symm hne)]; exact a4, a5,
        by rw [hthl, TcpLayerTopHandshakeHostLog.subLog_snoc_ne (Ne.symm hne)]; exact a6⟩
    passive_binding_sync := by
      rw [hthl, TcpLayerTopHandshakeHostLog.awaitsAt_snoc_ne (Ne.symm hne)]; exact hm.passive_binding_sync
    syn_recv_listen_carried := fun hsr hop => by
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop
      exact ⟨b1, b2, b3, b4, by rw [hthl, TcpLayerTopHandshakeHostLog.awaitsAt_snoc_ne (Ne.symm hne)]; exact b5, b6, b7⟩ }

theorem rowMatchesInc_snoc_fresh_other_back {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {m : U32} {l : List (CallsEv Msg)} {ev : CallsEv Msg}
    {nm n : Nat} {tg : Tagged Msg} {r0 : conn.Conn Bf Rn} {c0 : Inc Msg}
    (hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [.conn nm tg])
    (hne : n ≠ nm)
    (hm : RowMatchesInc m (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0) :
    RowMatchesInc m (bufLaw laws) (runsLaw laws) l n r0 c0 :=
  { hm with
    in_names := by
      have hm0 := hm.in_names
      rw [hthl, TcpLayerTopHandshakeHostLog.names_append] at hm0
      simp only [names, List.mem_append, List.mem_singleton] at hm0
      exact hm0.resolve_right hne
    listen_sync := fun hl => by
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
      exact ⟨a1, a2, a3, by rw [hthl, TcpLayerTopHandshakeHostLog.awaitsAt_snoc_ne (Ne.symm hne)] at a4; exact a4, a5,
        by rw [hthl, TcpLayerTopHandshakeHostLog.subLog_snoc_ne (Ne.symm hne)] at a6; exact a6⟩
    passive_binding_sync := by
      have h' := hm.passive_binding_sync
      rw [hthl, TcpLayerTopHandshakeHostLog.awaitsAt_snoc_ne (Ne.symm hne)] at h'; exact h'
    syn_recv_listen_carried := fun hsr hop => by
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop
      exact ⟨b1, b2, b3, b4, by rw [hthl, TcpLayerTopHandshakeHostLog.awaitsAt_snoc_ne (Ne.symm hne)] at b5; exact b5, b6, b7⟩ }

theorem fresh_open_hostQueueInv {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s s_in s' : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {ev : CallsEv Msg} {at_ : Usize}
    {row row' : conn.Conn Bf Rn} {g : U64} {back : Option (conn.Conn Bf Rn) → Rw}
    (hq : HostQueueInv mem laws s l)
    (heq_in : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem s_in { s with clock := s'.clock })
    (hs'_eq : s' = { s_in with rows := back (some row'), generation := g })
    (hslot : SlotSome mem s at_ row)
    (hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔ (at_ = j ∧ row' = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj))
    (howed_eq : owedState (l ++ [ev]) = owedState l)
    (hrep_eq : pendingReports (l ++ [ev]) = pendingReports l)
    (hrst : row.reset = conn.Reset.None)
    (hr'_rst : row'.reset = row.reset)
    (hrep0 : row.reports.pending = false)
    (hr'_repp : row'.reports.pending = false)
    (hpend_eq : rowPendingReports row' = rowPendingReports row)
    (hr'_cd : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hr'_nega : row'.retrans.negative_advice_owed = false) :
    HostQueueInv mem laws s' (l ++ [ev]) := by
  obtain ⟨hi_o, hi_os, hi_ol, _, _, _, _, hi_rep, hi_adv, hi_dm, hi_da, _, _, _, _⟩ := heq_in
  have ⟨_, _, _, hrow_s⟩ := hslot
  have hrow_nil : rowPendingReports row = [] := by
    obtain ⟨_, _, _, h2, -⟩ := hq.pending_reports_match
    by_contra hne; have := (h2 at_ row hslot).mpr hne; rw [hrep0] at this; cases this
  subst hs'_eq
  exact
    { owed_match := by
        obtain ⟨ost, h1, h2, h3, h4, h5, h6⟩ := hq.owed_match
        refine ⟨ost, by rw [howed_eq]; exact h1, by dsimp only; rw [hi_ol]; exact h2,
          fun k hk => by dsimp only at hk ⊢; rw [hi_o, hi_os]; exact h3 k (by rwa [← hi_ol]),
          h4, fun nm1 en1 hmem => ?_, fun j rj e' sq' tos' hop' tsp' tsv' tse' hsj hrst' => ?_⟩
        · obtain ⟨j, rj, e', sq', tos', hop', tsp', tsv', tse', hsj, hid, hrst', hmat⟩ := h5 nm1 en1 hmem
          have hja : j ≠ at_ := by
            intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
            obtain rfl := Option.some.inj (ok_inj hr2); rw [hrst] at hrst'; cases hrst'
          exact ⟨j, rj, e', sq', tos', hop', tsp', tsv', tse',
            (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrst', hmat⟩
        · rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [hr'_rst, hrst] at hrst'; cases hrst'
          · exact h6 j rj e' sq' tos' hop' tsp' tsv' tse' hsj hrst'
      deferred_rows_sync := fun ⟨j, rj, hsj, hne, hcd⟩ => by
        dsimp only; rw [hi_dm]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact False.elim (hcd hr'_cd)
        · exact hq.deferred_rows_sync ⟨j, rj, hsj, hne, hcd⟩
      deferred_row_logged := fun j rj hsj hne hcd => by
        dsimp only; rw [hi_da]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact False.elim (hcd hr'_cd)
        · exact List.mem_append_left _ (hq.deferred_row_logged j rj hsj hne hcd)
      deferred_tw_live := fun j rj hsj hne hcd => by
        dsimp only; rw [hi_da]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact False.elim (hcd hr'_cd)
        · deferred_tw (hq.deferred_tw_live j rj hsj hne hcd)
      deferred_owed_imp := fun hne => by
        dsimp only at hne ⊢; rw [hi_ol]; exact hq.deferred_owed_imp (by rwa [← hi_dm])
      deferred_mask_bits := by dsimp only; rw [hi_dm]; exact hq.deferred_mask_bits
      deferred_at_far := fun hz => by
        dsimp only at hz ⊢; rw [hi_da]; exact hq.deferred_at_far (by rwa [← hi_dm])
      reports_owed_sound := fun hf j rj hsj => by
        dsimp only at hf
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hr'_repp
        · exact hq.reports_owed_sound (by rwa [← hi_rep]) j rj hsj
      advice_owed_sound := fun hf j rj hsj => by
        dsimp only at hf
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hr'_nega
        · exact hq.advice_owed_sound (by rwa [← hi_adv]) j rj hsj
      pending_reports_match := by
        obtain ⟨prs, h1, hnd_p, h2, h3⟩ := hq.pending_reports_match
        refine ⟨prs, by rw [hrep_eq]; exact h1, hnd_p, fun j rj hsj => ?_, fun nm1 r1 => ?_⟩
        · rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [hpend_eq, hrow_nil]; simp [hr'_repp]
          · exact h2 j rj hsj
        · rw [h3 nm1 r1]; constructor
          · rintro ⟨j, rj, hsj, hid, hrp⟩
            have hja : j ≠ at_ := by
              intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
              obtain rfl := Option.some.inj (ok_inj hr2); rw [hrow_nil] at hrp; cases hrp
            exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrp⟩
          · rintro ⟨j, rj, hsj, hid, hrp⟩
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpend_eq, hrow_nil] at hrp; cases hrp
            · exact ⟨j, rj, hsj, hid, hrp⟩ }

theorem fresh_open_dynamicClockInv {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {receiveBytes : Usize}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {curMtu : U32} {s s_in s' : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {ev : CallsEv Msg} {nm : Nat} {tg : Tagged Msg}
    {now eff : U64} {at_ : Usize} {row' : conn.Conn Bf Rn} {g : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (clk : DynamicClockInv mem laws receiveBytes key cookieKey curMtu s l)
    (heff : eff.val = max s.clock.val (callTime now))
    (heq_in : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem s_in { s with clock := eff })
    (hs'_eq : s' = { s_in with rows := back (some row'), generation := g })
    (hcnt' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔ (at_ = j ∧ row' = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj))
    (hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [.conn nm tg])
    (hev_t : ev.time = some ((tcpHostForm receiveBytes 0#u32 key (tcpCookieTags cookieKey)).clock l now))
    (htg_t : tg.ev.time = some ((tcpHostForm receiveBytes 0#u32 key (tcpCookieTags cookieKey)).clock l now))
    (hr'_now : row'.now.val ≤ eff.val)
    (hr'_ecn : EcnHoldClock row' eff)
    (hr'_isn : FreshIsnClock key row' eff) :
    DynamicClockInv mem laws receiveBytes key cookieKey curMtu s' (l ++ [ev]) := by
  obtain ⟨hi_o, hi_os, hi_ol, hi_k, hi_t, _, _, _, _, hi_dm, hi_da, hi_clk, _, _, _, hi_ck, ⟨_, hi_am, hi_dev⟩⟩ := heq_in
  let r := tcpHostForm receiveBytes 0#u32 key (tcpCookieTags cookieKey)
  have ht_ge : r.latest l ≤ r.clock l now := Nat.le_max_right _ _
  have hnd' : NonDecreasing (l ++ [ev]) :=
    TcpLayerTopHandshakeSpecs.nonDecreasing_snoc_ev clk.non_decreasing hev_t ht_ge
  have hlat_eq : r.latest (l ++ [ev]) = r.clock l now :=
    TcpLayerTopHandshakeStatusSet.latest_append_eq_clock l ev now hev_t
  have hclk_eq : eff.val = r.latest (l ++ [ev]) := by
    rw [hlat_eq, heff, clk.clock_eq]
    show max (r.latest l) (callTime now) = max (callTime now) (r.latest l); exact Nat.max_comm _ _
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have hs'_clk : s'.clock = eff := by rw [hs'_eq]; exact hi_clk
  have hlt_far : eff.val < seq.FAR.val := by rw [heff]; exact clk.to_clockInv.max_call_lt_far now
  refine
    { key_eq := by rw [hs'_eq]; exact hi_k.trans clk.key_eq
      non_decreasing := hnd'
      arrivals_dated := clk.arrivals_dated.append (.of_times (List.forall_mem_singleton.mpr hev_t) (by
        rw [List.append_cancel_left ((toHostLog_append l [ev]).symm.trans hthl)]
        exact List.forall_mem_singleton.mpr fun _ time => Option.some.inj (time.symm.trans htg_t)))
      clock_eq := by rw [hs'_clk]; exact hclk_eq
      host_time_le := fun e he' ta hta => by
        rw [hs'_clk]; rw [hthl, List.mem_append, List.mem_singleton] at he'
        rcases he' with hmem | rfl
        · exact Nat.le_trans (clk.host_time_le e hmem ta hta) hclk_le
        · simp only [HostEv.time] at hta; rw [htg_t, Option.some.injEq] at hta
          subst hta; rw [hclk_eq, hlat_eq]
      owed_cap_pos := by rw [hs'_eq]; exact hi_o.symm ▸ clk.owed_cap_pos
      owed_cap_ok := by rw [hs'_eq]; exact hi_o.symm ▸ clk.owed_cap_ok
      owed_len_le := by rw [hs'_eq]; dsimp only; rw [hi_ol, hi_o]; exact clk.owed_len_le
      owed_start_lt := by rw [hs'_eq]; dsimp only; rw [hi_os, hi_o]; exact clk.owed_start_lt
      turn_bound := fun n hn hpos => by
        rw [hcnt'] at hn; rw [hs'_eq]; dsimp only; rw [hi_t]; exact clk.turn_bound n hn hpos
      deferred_clock := fun hne => by
        rw [hs'_clk]; rw [hs'_eq] at hne ⊢; dsimp only at hne ⊢; rw [hi_da]
        exact Nat.le_trans (clk.deferred_clock (by rwa [← hi_dm])) hclk_le
      row_now_le := fun j rj hsj => by
        rw [hs'_clk]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hr'_now
        · exact Nat.le_trans (clk.row_now_le j rj hsj) hclk_le
      row_ecn_hold_clock := fun j rj hsj => by
        rw [hs'_clk]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hr'_ecn
        · exact (clk.row_ecn_hold_clock j rj hsj).clock_mono hclk_le
      row_fresh_isn := fun j rj hsj => by
        rw [hs'_clk]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hr'_isn
        · exact (clk.row_fresh_isn j rj hsj).clock_mono hclk_le
      clock_lt_far := by rw [hs'_clk]; exact hlt_far
      cookie_key_sync := by rw [hs'_eq]; exact hi_ck.trans clk.cookie_key_sync
      cookie_ack_mtu_zero := by rw [hs'_eq]; exact hi_am.trans clk.cookie_ack_mtu_zero
      device_mtu_eq := by rw [hs'_eq]; exact hi_dev.trans clk.device_mtu_eq
      device_mtu_range := clk.device_mtu_range }

theorem fresh_open_notBefore_due {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {incMtu0 incMtu' : Nat → Nat → U32}
    {s s' : Tcp M Bf Rn Rw Ow} {cs0 cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {ev : CallsEv Msg}
    {at_ : Usize} {row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hnb0 : MtuNotBeforeInv incMtu0 mem laws s cs0 l)
    (hdue0 : MtuDueInv incMtu0 mem laws s cs0 l)
    (hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔ (at_ = j ∧ row' = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj))
    (hact_cases : ∀ j rj c0, MtuActiveRowInc incMtu' mem laws s' cs' (l ++ [ev]) j rj c0 →
      (at_ = j ∧ row' = rj ∧ inc = c0) ∨ (j ≠ at_ ∧ MtuActiveRowInc incMtu0 mem laws s cs0 l j rj c0))
    (hclk_le : s.clock.val ≤ s'.clock.val)
    (hrep_eq : s'.reports_owed = s.reports_owed)
    (hproto : inc.proto = [])
    (hr'_tr : row'.timers.retransmit = seq.FAR)
    (hr'_tp : row'.timers.persist = seq.FAR)
    (hr'_ttw : row'.timers.time_wait = seq.FAR)
    (hr'_twf : row'.tw_at_far = false)
    (hr'_ta : row'.timers.ack = seq.FAR)
    (hr'_ti : row'.timers.idle = seq.FAR)
    (hr'_tw : row'.timers.wake = seq.FAR)
    (hr'_not_tw : row'.state ≠ .TimeWait)
    (hr'_uta : row'.user_timeout_at = seq.FAR)
    (hr'_kaa : row'.keep_alive_at = seq.FAR)
    (hr'_kow : row'.keep_alive_owed = conn.KeepAlive.No)
    (hr'_idl : row'.idle = conn.Idle.Off)
    (hr'_rcfg : 1000 ≤ row'.rtt_config.minimum.val ∧
      row'.rtt_config =
        { granularity := 1#u64, initial_rto := 1000#u64,
          minimum := 1000#u64, maximum := some 60000#u64 })
    (hr'_syn_due : row'.state = .SynSent → row'.send.next = row'.send.iss → RowReadyOrDeferred row')
    (hr'_sfin : row'.send.fin = conn.Fin.None)
    (hr'_unacked : row'.send.una.val < row'.send.max.val → row'.state = .Listen)
    (hr'_unsent : HasFourTuple row'.state → row'.state ≠ .SynSent → False)
    (hr'_rst : row'.reset = conn.Reset.None)
    (hr'_no_obl : TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened (inc.own.any Ev.isRebuilt)) :
    MtuNotBeforeInv incMtu' mem laws s' cs' (l ++ [ev]) ∧
    MtuDueInv incMtu' mem laws s' cs' (l ++ [ev]) := by
  refine ⟨?_, ?_⟩
  · exact
      { rto_floor := fun j rj c0 ha => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · intro hc; exact False.elim (hc hr'_tr)
          · exact hnb0.rto_floor j rj c0 ha0
        persist_floor := fun j rj c0 ha => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · intro hc; exact False.elim (hc hr'_tp)
          · exact hnb0.persist_floor j rj c0 ha0
        persist_at_una := fun j rj c0 ha => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · intro hc; exact False.elim (hc hr'_tp)
          · exact (hnb0.persist_at_una j rj c0 ha0).clock_mono hclk_le
        time_wait_exact := fun j rj c0 ha => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · intro hc; exact False.elim (hr'_not_tw hc)
          · exact hnb0.time_wait_exact j rj c0 ha0
        time_wait_only := fun j rj hsj hne => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact ⟨hr'_ttw, hr'_twf⟩
          · exact hnb0.time_wait_only j rj hsj hne
        user_timeout_valid := fun j rj hsj hne => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact False.elim (hne hr'_uta)
          · exact hnb0.user_timeout_valid j rj hsj hne
        idle_positive_and_eligible := fun j rj hsj hid => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact False.elim (hid hr'_ti)
          · exact hnb0.idle_positive_and_eligible j rj hsj hid
        idle_deadlines_exact := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact ⟨by simp [hr'_ti, hr'_kaa, hr'_uta], fun _ => hr'_kow,
              fun _ => ⟨hr'_kaa, hr'_uta, hr'_kow⟩, (fun h0 => by rw [hr'_idl] at h0; cases h0),
              KaOwedDue.of_no hr'_kow⟩
          · exact hnb0.idle_deadlines_exact j rj hsj
        rtt_min_floor := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact hr'_rcfg
          · exact hnb0.rtt_min_floor j rj hsj
        timers_wake_eq := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · simp [hr'_tw, hr'_tr, hr'_ta, hr'_ttw, hr'_tp, hr'_ti]
          · exact hnb0.timers_wake_eq j rj hsj }
  · exact
      { owed_conn_replies := fun j rj c0 ha => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · intro hc; rw [hproto] at hc; exact False.elim (hc rfl)
          · intro hne; exact owedHeld_mono (hdue0.owed_conn_replies j rj c0 ha0 hne) hclk_le
        active_open_syn_due := fun j rj c0 ha => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · exact fun hss hnx => Or.inl (hr'_syn_due hss hnx)
          · exact fun hss hnx => (hdue0.active_open_syn_due j rj c0 ha0 hss hnx).imp id
              (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by omega)⟩)
        fin_queued_ready := fun j rj c0 ha hq => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · rw [hr'_sfin] at hq; cases hq
          · exact hdue0.fin_queued_ready j rj c0 ha0 hq
        ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · rw [hproto] at hidx; cases hidx
          · obtain ⟨a1, a2, a3, hdisj⟩ := hdue0.ack_deadline_armed j rj c0 idx rx ha0 hidx hna hno
            refine ⟨a1, a2, a3, ?_⟩
            rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl ⟨d2a, d2b,
                hdef.imp TcpLayerTopHandshakeStatusSet.ackDeferredBelow_append_left (fun _ => by omega)⟩)
            · exact Or.inr (Or.inr d3)
        unacked_rto_armed := fun j rj c0 t0 ha heo => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · rw [hproto] at heo; cases heo
          · obtain ⟨hlt, hdisj⟩ := hdue0.unacked_rto_armed j rj c0 t0 ha0 heo
            refine ⟨hlt, ?_⟩
            rcases hdisj with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (d3.clock_mono hclk_le))
        unacked_retransmit_armed := fun j rj c0 ha hlt => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · exact Or.inr (Or.inr (hr'_unacked hlt))
          · rcases hdue0.unacked_retransmit_armed j rj c0 ha0 hlt with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl (d2.clock_mono hclk_le))
            · exact Or.inr (Or.inr d3)
        zwp_armed := fun j rj c0 b ha hpw hlen => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · rw [hproto] at hpw; cases hpw
          · obtain ⟨h1, h2⟩ := hdue0.zwp_armed j rj c0 b ha0 hpw hlen
            refine ⟨fun heq => ?_, fun hlt => ?_⟩
            · rcases h1 heq with d1 | d2 | hrt_zwp | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (Or.inl hrt_zwp))
              · exact Or.inr (Or.inr (Or.inr (d3.clock_mono hclk_le)))
            · rcases h2 hlt with d1 | d2 | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (d3.clock_mono hclk_le))
        fin_queued_progress := fun j rj c0 ha hq => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · rw [hr'_sfin] at hq; cases hq
          · rcases hdue0.fin_queued_progress j rj c0 ha0 hq with d1 | d2 | d3 | d4
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (Or.inl d3))
            · exact Or.inr (Or.inr (Or.inr (by omega)))
        unsent_progress := fun j rj c0 ha hft hns hpos0 hum => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · exact False.elim (hr'_unsent hft hns)
          · rcases hdue0.unsent_progress j rj c0 ha0 hft hns hpos0 hum with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (by omega))
        pending_reset_tracked := fun j rj hsj hnr => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact False.elim (hnr hr'_rst)
          · exact hdue0.pending_reset_tracked j rj hsj hnr
        pending_report_pullable := fun j rj c0 ha hnp => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
          · exact False.elim (hnp hr'_no_obl)
          · rw [hrep_eq]; exact hdue0.pending_report_pullable j rj c0 ha0 hnp }

end FreshOpenHelpers

end StackGlue.Poll
