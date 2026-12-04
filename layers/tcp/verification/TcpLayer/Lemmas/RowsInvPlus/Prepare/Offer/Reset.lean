import TcpLayer.Lemmas.RowsInvPlus
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.RowsInvPlus.Timers
import TcpLayer.Lemmas.RowsInvPlus.Returns
import TcpLayer.Lemmas.RowsInvPlus.Syn.Emit
import TcpLayer.Lemmas.RowsInvPlus.Syn.Rto
import TcpLayer.Lemmas.Row.Path.Native
import TcpLayer.Lemmas.Timers.Deferred
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Reset
import TcpLayer.Lemmas.Timers.Progress.Wrap
import TcpLayer.Lemmas.Timers.ColdReset
import TcpLayer.Lemmas.Timers.Row.Deferred
import TcpLayer.Lemmas.Timers.OfferRow
import TcpLayer.Lemmas.Timers.OfferRow.Inputs
import TcpLayer.Lemmas.Timers.IdleRestart
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Residual
import TcpLayer.Lemmas.Timers.Tick.HeldFuture
import TcpLayer.Lemmas.Timers.Row.Emit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs
import TcpLayer.Lemmas.Timers.Emit.Sent
import TcpLayer.Step.Timers.PrepareCompose
import TcpLayer.Lemmas.Timers.Finished
import TcpLayer.Top.Phases
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.MinimalDefs
import TcpLayer.Lemmas.RowsInvPlus.Prepare.StepClock
import TcpLayer.Lemmas.ClockFrame
/-! # TcpLayerTopRowsInvPlusPrepare: offer_reset and the offer tail's reset or quiet case -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery (RowRecovery KarnUnsampled RtoEst LastSendLe)
open TcpLayerTopRowReads (RowReads SynSentFresh CrossingTaken CrossingAwaited
  OurSynIss PeerSynIrs UnsentWnd UnsentCrossing AwaitedSyns ReopenedSettled FinAckOwed
  AwaitedFresh SynRecvMaxLe)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersChosen (deferRow canArmDeferredFirst firstDeferredEvent)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

section ResetLifecycle
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Transfer `TcpTopInvPlus` across `TcpObsEq`. -/
theorem tcpTopInvPlus_of_obsEq {a b : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (hobs : TcpLayerTopDataGeneralDefs.TcpObsEq mem a b)
    (H : TcpTopInvPlus mem laws config key b l h) :
    TcpTopInvPlus mem laws config key a l h := by
  obtain ⟨cs, hR, hRows, hNB, hDue⟩ := H.witness
  obtain ⟨relA, rowsA, nbA, dueA⟩ :=
    TcpLayerTopRowsInvPlusSteps.tcpTopRel_of_obsEq_with_records_plus hobs H.toRel hR hRows hNB hDue
  exact ⟨relA.kept, relA.clock_inv, relA.host_queue, ⟨cs, hR, rowsA, nbA, dueA⟩,
    relA.no_wire_close, relA.no_rtt_cleared, relA.open_first⟩

private theorem mem_of_mem_eraseFirstAbort_local (nm : Nat) :
    ∀ (l : List (Nat × QueuedReply)) (p : Nat × QueuedReply),
      p ∈ eraseFirstAbort nm l → p ∈ l
  | [], _, hp => by cases hp
  | q :: qs, p, hp => by
    unfold eraseFirstAbort at hp
    by_cases hq : (q.1 == nm) = true
    · simp only [hq, ↓reduceIte] at hp; exact List.mem_cons_of_mem q hp
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem q (mem_of_mem_eraseFirstAbort_local nm qs p hp)

private theorem eraseFirstAbort_nodup_local (nm : Nat) :
    ∀ l : List (Nat × QueuedReply), (l.map Prod.fst).Nodup →
      ((eraseFirstAbort nm l).map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | (n, e) :: rest, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold eraseFirstAbort
    by_cases h : (n == nm) = true
    · simp only [h, ↓reduceIte]; exact hnd.2
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => hnd.1 ?_, eraseFirstAbort_nodup_local nm rest hnd.2⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hmem
      exact List.mem_map.2 ⟨p, mem_of_mem_eraseFirstAbort_local nm rest p hp, rfl⟩

private theorem mem_eraseFirstAbort_iff_local (nm : Nat) :
    ∀ l : List (Nat × QueuedReply), (l.map Prod.fst).Nodup →
      ∀ nm' e, (nm', e) ∈ eraseFirstAbort nm l ↔ (nm', e) ∈ l ∧ nm' ≠ nm
  | [], _, _, _ => by simp [eraseFirstAbort]
  | (n, e0) :: rest, hnd, nm', e => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold eraseFirstAbort
    by_cases h : (n == nm) = true
    · have hneq : n = nm := by simpa using h
      subst hneq
      simp only [h, ↓reduceIte, List.mem_cons]
      constructor
      · intro hmem
        refine ⟨Or.inr hmem, fun heq => hnd.1 ?_⟩
        subst heq; exact List.mem_map.2 ⟨(nm', e), hmem, rfl⟩
      · rintro ⟨hmem | hmem, hne⟩
        · cases hmem; exact absurd rfl hne
        · exact hmem
    · have hne_n : n ≠ nm := by simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rw [mem_eraseFirstAbort_iff_local nm rest hnd.2 nm' e]
      constructor
      · rintro (heq | ⟨hmem, hne⟩)
        · cases heq; exact ⟨Or.inl rfl, hne_n⟩
        · exact ⟨Or.inr hmem, hne⟩
      · rintro ⟨heq | hmem, hne⟩
        · exact Or.inl heq
        · exact Or.inr ⟨hmem, hne⟩

private theorem find_aborts_of_mem_nodup_local (nm : Nat) (e : QueuedReply) :
    ∀ l : List (Nat × QueuedReply), (l.map Prod.fst).Nodup → (nm, e) ∈ l →
      l.find? (fun p => p.1 == nm) = some (nm, e)
  | [], _, hmem => by cases hmem
  | (n, e0) :: rest, hnd, hmem => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?]
    rcases List.mem_cons.1 hmem with heq | hrest
    · cases heq; simp
    · have hne : n ≠ nm := fun heq => by
        subst heq; exact hnd.1 (List.mem_map.2 ⟨(n, e), hrest, rfl⟩)
      have hb : (n == nm) = false := by simp [hne]
      simp only [hb]
      exact find_aborts_of_mem_nodup_local nm e rest hnd.2 hrest

private theorem owe_with_reset_exact_local
    (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) (sq : U32) (tos : U8) (hop : Option U8)
    (ts_present : Bool) (ts_val ts_ecr : U32)
    (hcap_ok : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (hstart : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length) :
    let cap := ((owedLaw laws).view s.owed).length
    let idx := (s.owed_start.val + s.owed_len.val) % cap
    ∃ s2, Tcp.owe_with_ts mem s ends (.Reset sq) tos hop ts_present ts_val ts_ecr = ok s2 ∧
      s2.rows = s.rows ∧ s2.clock = s.clock ∧ s2.turn = s.turn ∧
      s2.key = s.key ∧ s2.reports_owed = s.reports_owed ∧ s2.advice_owed = s.advice_owed ∧
      s2.deferred_mask = s.deferred_mask ∧ s2.deferred_at = s.deferred_at ∧
      s2.owed_start = s.owed_start ∧
      s2.owed_len.val = s.owed_len.val + 1 ∧
      ((owedLaw laws).view s2.owed).length = cap ∧
      ∀ j, j < cap →
        ((owedLaw laws).view s2.owed).val[j]? =
          if j = idx then some (abortResetOwed ends sq tos hop ts_present ts_val ts_ecr)
          else ((owedLaw laws).view s.owed).val[j]? := by
  set cap := ((owedLaw laws).view s.owed).length
  set idx := (s.owed_start.val + s.owed_len.val) % cap
  obtain ⟨back, hmut, hback⟩ := (owedLaw laws).as_mut s.owed
  have hlen_places : (Slice.len ((owedLaw laws).view s.owed)).val = cap := Slice.len_val _
  have hnge : ¬ (s.owed_len ≥ Slice.len ((owedLaw laws).view s.owed)) := by
    intro hge; have : (Slice.len ((owedLaw laws).view s.owed)).val ≤ s.owed_len.val := hge; omega
  obtain ⟨at_, hat, hatv⟩ :=
    ok_of_spec (UScalar.add_spec (x := s.owed_start) (y := s.owed_len) (by scalar_tac))
  have hat1_ex : ∃ at1 : Usize,
      (if at_ ≥ Slice.len ((owedLaw laws).view s.owed)
        then at_ - Slice.len ((owedLaw laws).view s.owed) else ok at_) = ok at1 ∧
      at1.val = idx := by
    by_cases hge : at_ ≥ Slice.len ((owedLaw laws).view s.owed)
    · have hgev : cap ≤ at_.val := by rw [← hlen_places]; exact hge
      obtain ⟨d, hd, _⟩ :=
        ok_of_spec (UScalar.sub_spec (x := at_) (y := Slice.len ((owedLaw laws).view s.owed)) (by omega))
      have hdv : d.val = at_.val - (Slice.len ((owedLaw laws).view s.owed)).val :=
        (TcpLayerScoreboard.sub_ok _ _ d hd).2
      refine ⟨d, by simp only [hge, ↓reduceIte, hd], ?_⟩
      rw [hdv, hlen_places, hatv]
      have hlt2 : s.owed_start.val + s.owed_len.val < 2 * cap := by omega
      have hmod : (s.owed_start.val + s.owed_len.val) % cap =
          s.owed_start.val + s.owed_len.val - cap := by
        have h1 : (s.owed_start.val + s.owed_len.val - cap) % cap =
            s.owed_start.val + s.owed_len.val - cap := Nat.mod_eq_of_lt (by omega)
        have h2 : s.owed_start.val + s.owed_len.val =
            (s.owed_start.val + s.owed_len.val - cap) + cap := by omega
        conv_lhs => rw [h2, Nat.add_mod_right, h1]
      exact hmod.symm
    · have hltv : at_.val < cap := by
        have : ¬ (Slice.len ((owedLaw laws).view s.owed)).val ≤ at_.val := hge; omega
      refine ⟨at_, by simp only [hge, ↓reduceIte], ?_⟩
      rw [hatv]; exact (Nat.mod_eq_of_lt (by omega)).symm
  obtain ⟨at1, hat1, hat1v⟩ := hat1_ex
  have hat1_lt : at1.val < ((owedLaw laws).view s.owed).length := by
    rw [hat1v]; exact Nat.mod_lt _ (by omega)
  let item : Owed := abortResetOwed ends sq tos hop ts_present ts_val ts_ecr
  obtain ⟨places1, hupd, hupd_eq⟩ :=
    ok_of_spec (Slice.update_spec ((owedLaw laws).view s.owed) at1 item hat1_lt)
  have hlen1 : places1.length = cap := by rw [hupd_eq]; simp [Slice.length, cap]
  obtain ⟨i, hi, hiv⟩ :=
    ok_of_spec (UScalar.add_spec (x := s.owed_len) (y := 1#usize) (by scalar_tac))
  have hiv' : i.val = s.owed_len.val + 1 := by simpa using hiv
  let s2 : Tcp M Bf Rn Rw Ow := { s with owed := back places1, owed_len := i }
  have howe : Tcp.owe_with_ts mem s ends (.Reset sq) tos hop ts_present ts_val ts_ecr = ok s2 := by
    unfold Tcp.owe_with_ts
    rw [hmut, bind_ok]
    dsimp only [item, abortResetOwed] at hupd
    simp only [uncurry_apply_pair, hnge, ↓reduceIte, hat, bind_ok, hat1, hupd, hi, s2]
  refine ⟨s2, howe, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hiv', ?_, ?_⟩
  · change ((owedLaw laws).view (back places1)).length = cap
    rw [hback places1 hlen1]; exact hlen1
  · intro j hj
    change ((owedLaw laws).view (back places1)).val[j]? = _
    rw [hback places1 hlen1, hupd_eq, Slice.set_val_eq]
    by_cases hjeq : j = (s.owed_start.val + s.owed_len.val) % cap
    · simp only [hjeq, ↓reduceIte]
      have hat1v' : at1.val = (s.owed_start.val + s.owed_len.val) % cap := hat1v
      rw [← hat1v']
      exact List.getElem?_set_self (by simpa [Slice.length] using hat1_lt)
    · simp only [hjeq, ↓reduceIte]
      have hat1v' : at1.val = (s.owed_start.val + s.owed_len.val) % cap := hat1v
      exact List.getElem?_set_ne (by rw [hat1v']; exact Ne.symm hjeq)

/-- Unconditional `Tcp.offer_reset` over `TcpTopInvPlus`: slot `at_` is already `Closed`
and is rewritten to `{ row with incarnation.state := .Closed, owes := false, reset := .None }`,
so `recordsInv_gone` preserves `RecordsInv` at `H`'s witness `cs`. -/
theorem offer_reset_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (at_ : Usize) (row : conn.Conn Bf Rn)
    (ends : conn.Ends) (sq : U32) (tos : U8) (hop : Option U8)
    (ts_p : Bool) (ts_v ts_e : U32)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hslot : SlotSome mem s at_ row)
    (hrst : row.reset = conn.Reset.Owed ends sq tos hop ts_p ts_v ts_e)
    (hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length) :
    let o_head : Owed :=
      if s.owed_len = 0#usize then abortResetOwed ends sq tos hop ts_p ts_v ts_e
      else ((owedLaw laws).view s.owed).val[s.owed_start.val]'H.clock_inv.owed_start_lt
    ∃ s' es, Tcp.offer_reset mem s at_ (TcpLayerStepClock.clockAt now) = ok (some (TcpLayerTopTimersReset.owedHdrLen o_head), s') ∧
      s'.prepared = Prepared.Reset ∧
      0 < s'.owed_len.val ∧
      s'.clock = effNow s now ∧
      s'.deferred_mask = s.deferred_mask ∧
      s'.deferred_at = s.deferred_at ∧
      TcpTopInvPlus mem laws config key s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At
        ((tcpHostForm config.receive_bytes key).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key) l es
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) ∧
      Slice.index_usize ((owedLaw laws).view s'.owed) s'.owed_start = ok o_head := by
  dsimp only
  obtain ⟨cs, hR, ⟨hRows, hRec⟩, hnb, hdue⟩ := H.witness
  have hci := H.clock_inv
  have hq := H.host_queue
  obtain ⟨n, hn, hcfg⟩ := hRows.count_ok
  obtain ⟨n_at, hcnt_at, hlt_at, hrow_at⟩ := hslot
  rw [hn] at hcnt_at; obtain rfl := ok_inj hcnt_at
  have hat_lt : at_.val < n.val := hlt_at
  have hslot' : SlotSome mem s at_ row := ⟨n, hn, hat_lt, hrow_at⟩
  have hclosed : row.state = conn.State.Closed := by
    by_contra hne
    exact absurd (hRows.live_no_reset at_ row hslot' hne) (by rw [hrst]; intro h0; cases h0)
  let s1 := stepped s now
  have hs1_rows : s1.rows = s.rows := by unfold s1 stepped; split <;> rfl
  have hs1_clk : s1.clock = effNow s now := stepped_clock s now
  have hs1_ow : s1.owed = s.owed := by unfold s1 stepped; split <;> rfl
  have hs1_os : s1.owed_start = s.owed_start := by unfold s1 stepped; split <;> rfl
  have hs1_ol : s1.owed_len = s.owed_len := by unfold s1 stepped; split <;> rfl
  have hs1_dm : s1.deferred_mask = s.deferred_mask := by unfold s1 stepped; split <;> rfl
  have hs1_da : s1.deferred_at = s.deferred_at := by unfold s1 stepped; split <;> rfl
  have hs1_ro : s1.reports_owed = s.reports_owed := by unfold s1 stepped; split <;> rfl
  have hs1_ao : s1.advice_owed = s.advice_owed := by unfold s1 stepped; split <;> rfl
  have hs1_key : s1.key = s.key := by unfold s1 stepped; split <;> rfl
  have hs1_turn : s1.turn = s.turn := by unfold s1 stepped; split <;> rfl
  obtain ⟨o0, back0, hrow0, hmut0⟩ := laws.rows.1 s.rows at_
  rw [hrow_at] at hrow0; obtain rfl := (ok_inj hrow0).symm
  let r2 : conn.Conn Bf Rn :=
    { row with incarnation.state := conn.State.Closed, owes := false, reset := conn.Reset.None }
  obtain ⟨hc1, hread1⟩ := laws.rows.2.1 s.rows at_ row back0 hmut0 r2
  rw [hn] at hc1
  let s1r : Tcp M Bf Rn Rw Ow := { s1 with rows := back0 (some r2) }
  obtain ⟨s2, howe2, h2_rows, h2_clk, h2_turn, h2_key, h2_ro, h2_ao, h2_dm, h2_da,
    h2_os, h2_ol, h2_cap, h2_get⟩ :=
    owe_with_reset_exact_local (mem := mem) (laws := laws) s1r ends sq tos hop ts_p ts_v ts_e
      (by change ((owedLaw laws).view s1.owed).length ≤ _; rw [hs1_ow]; exact hci.owed_cap_ok)
      (by change s1.owed_start.val < ((owedLaw laws).view s1.owed).length; rw [hs1_ow, hs1_os]; exact hci.owed_start_lt)
      (by change s1.owed_len.val < ((owedLaw laws).view s1.owed).length; rw [hs1_ow, hs1_ol]; exact hroom)
  dsimp only [s1r] at h2_rows h2_clk h2_turn h2_key h2_ro h2_ao h2_dm h2_da h2_os h2_ol h2_cap h2_get
  rw [hs1_ol] at h2_ol
  rw [hs1_ow] at h2_cap
  rw [hs1_ow, hs1_os, hs1_ol] at h2_get
  let s' : Tcp M Bf Rn Rw Ow := { s2 with prepared := Prepared.Reset }
  have hstart2 : s2.owed_start.val < ((owedLaw laws).view s2.owed).length := by
    rw [h2_os, hs1_os, h2_cap]; exact hci.owed_start_lt
  obtain ⟨o1, ho1, ho1v⟩ :=
    ok_of_spec (Slice.index_usize_spec ((owedLaw laws).view s2.owed) s2.owed_start hstart2)
  have ho1_eq : o1 = (if s.owed_len = 0#usize
      then abortResetOwed ends sq tos hop ts_p ts_v ts_e
      else ((owedLaw laws).view s.owed).val[s.owed_start.val]'hci.owed_start_lt) := by
    have hget1 := h2_get s.owed_start.val hci.owed_start_lt
    have hidx1 : ((owedLaw laws).view s2.owed).val[s.owed_start.val]? = some o1 := by
      have h1 : s2.owed_start.val = s.owed_start.val := by rw [h2_os, hs1_os]
      rw [← h1, List.getElem?_eq_getElem hstart2, ho1v]
    rw [hidx1] at hget1
    by_cases hlen0 : s.owed_len = 0#usize
    · have hmod : s.owed_start.val =
          (s.owed_start.val + s.owed_len.val) % ((owedLaw laws).view s.owed).length := by
        rw [hlen0]; change s.owed_start.val = (s.owed_start.val + 0) % _
        rw [Nat.add_zero, Nat.mod_eq_of_lt hci.owed_start_lt]
      rw [← hmod] at hget1
      simp only [hlen0, ↓reduceIte] at hget1 ⊢
      exact Option.some.inj hget1
    · have hlen_pos : 0 < s.owed_len.val := by
        have hnv : s.owed_len.val ≠ 0 := fun h0 => hlen0 (UScalar.eq_of_val_eq h0)
        omega
      have hne_mod : s.owed_start.val ≠
          (s.owed_start.val + s.owed_len.val) % ((owedLaw laws).view s.owed).length := by
        set cap := ((owedLaw laws).view s.owed).length
        have hstart_lt : s.owed_start.val < cap := hci.owed_start_lt
        have hroom_lt : s.owed_len.val < cap := hroom
        by_cases hlt : s.owed_start.val + s.owed_len.val < cap
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have hsub : s.owed_start.val + s.owed_len.val =
              (s.owed_start.val + s.owed_len.val - cap) + cap := by omega
          have hmod : (s.owed_start.val + s.owed_len.val) % cap =
              s.owed_start.val + s.owed_len.val - cap := by
            conv_lhs => rw [hsub, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hmod]; omega
      simp only [hlen0, hne_mod, ↓reduceIte, List.getElem?_eq_getElem hci.owed_start_lt] at hget1 ⊢
      exact Option.some.inj hget1
  have hadd12 : fictionet_proto_tcp.segment.FIXED_LEN + 12#usize = ok 32#usize := by
    have hspec := UScalar.add_spec (x := fictionet_proto_tcp.segment.FIXED_LEN) (y := 12#usize)
      (by unfold fictionet_proto_tcp.segment.FIXED_LEN; scalar_tac)
    obtain ⟨v, hv, hvv⟩ := ok_of_spec hspec
    rw [hv]; congr 1; apply UScalar.eq_of_val_eq
    have hfv : fictionet_proto_tcp.segment.FIXED_LEN.val = 20 := by
      simp [fictionet_proto_tcp.segment.FIXED_LEN]
    have h12 : (12#usize : Usize).val = 12 := rfl
    have h32 : (32#usize : Usize).val = 32 := rfl
    omega
  have hoffer : Tcp.offer_reset mem s at_ (TcpLayerStepClock.clockAt now) = ok (some (TcpLayerTopTimersReset.owedHdrLen
      (if s.owed_len = 0#usize then abortResetOwed ends sq tos hop ts_p ts_v ts_e
       else ((owedLaw laws).view s.owed).val[s.owed_start.val]'hci.owed_start_lt)), s') := by
    unfold Tcp.offer_reset
    rw [(owedLaw laws).as_ref, bind_ok]
    have hnot_ge : ¬ (s.owed_len >= Slice.len ((owedLaw laws).view s.owed)) := by
      intro hge
      have hgev : (Slice.len ((owedLaw laws).view s.owed)).val ≤ s.owed_len.val := hge
      rw [Slice.len_val] at hgev; omega
    simp only [hnot_ge, ↓reduceIte]
    rw [TcpLayerStepClock.step_clock_clockAt, bind_ok]
    have hsr : (stepped s now).rows = s.rows := hs1_rows
    simp only [uncurry_apply_pair, hsr, hmut0, bind_ok, hrst, hclosed, ↓reduceIte]
    change (do let self2 ← Tcp.owe_with_ts mem s1r ends (arrive.Reply.Reset sq) tos hop ts_p ts_v ts_e
               let s2_sl ← mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self2.owed
               let o1_v ← Slice.index_usize s2_sl self2.owed_start
               if o1_v.ts_present = true then do
                 let i1 ← fictionet_proto_tcp.segment.FIXED_LEN + 12#usize
                 ok (some i1, { self2 with prepared := Prepared.Reset })
               else
                 ok (some fictionet_proto_tcp.segment.FIXED_LEN, { self2 with prepared := Prepared.Reset })) = _
    cases hts : (if s.owed_len = 0#usize then abortResetOwed ends sq tos hop ts_p ts_v ts_e
        else ((owedLaw laws).view s.owed).val[s.owed_start.val]'hci.owed_start_lt).ts_present <;>
      simp [howe2, (owedLaw laws).as_ref, ho1, ho1_eq, TcpLayerTopTimersReset.owedHdrLen, hts, hadd12, s']
  let nm := slotRecordId at_ row
  let ev : CallsEv Msg := .flushAbort (effNow s now).val nm
  have hclk_le : s.clock.val ≤ (effNow s now).val := by rw [effNow_val]; exact Nat.le_max_right _ _
  have hsame : toHostLog (l ++ [ev]) = toHostLog l := by rw [toHostLog_append]; simp [toHostLog, ev]
  have hnd : NonDecreasing (l ++ [ev]) :=
    TcpLayerTopTimersReset.nonDecreasing_append_singleton hci.non_decreasing
      (fun e he ta hta => le_trans (TcpLayerTopTimersReset.calls_time_le_clock hci e he ta hta) hclk_le) rfl
  obtain ⟨ost, host, host_len, host_rep, host_nd, host_ab1, host_ab2⟩ := hq.owed_match
  obtain ⟨entry, hentry_mem, hentry_m⟩ := host_ab2 at_ row ends sq tos hop ts_p ts_v ts_e hslot' hrst
  have hfind := find_aborts_of_mem_nodup_local nm entry ost.aborts host_nd hentry_mem
  let ost' : OwedState :=
    { replies := ost.replies ++ [entry], aborts := eraseFirstAbort nm ost.aborts }
  have host' : owedState (l ++ [ev]) = some ost' := by
    unfold owedState at host ⊢
    rw [owedFrom_append, host]
    simp only [Option.bind_some, owedFrom, HostCalls.owedStep, ev, hfind, ost']
  obtain ⟨prs, hprs, hprs_rest⟩ := hq.pending_reports_match
  have hprs' : pendingReports (l ++ [ev]) = some prs := by
    unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl
  have hKept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ [ev]) h :=
    TcpLayerTopTimersReset.kept_append_same_host_silent H.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
      ⟨ost', host'⟩ ⟨prs, hprs'⟩ hnd
  have hslot_iff : ∀ j r', SlotSome mem s' j r' ↔
      (j = at_ ∧ r' = r2) ∨ (j ≠ at_ ∧ SlotSome mem s j r') := by
    intro j r'
    unfold SlotSome
    change (∃ n', mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows = ok n' ∧ j.val < n'.val ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j = ok (some r')) ↔ _
    rw [h2_rows]
    constructor
    · rintro ⟨n', hn', hjlt, hr'⟩
      rw [hc1] at hn'; obtain rfl := ok_inj hn'
      rw [hread1 j] at hr'
      by_cases hj : j = at_
      · subst hj; simp only [↓reduceIte] at hr'
        exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr')).symm⟩
      · simp only [hj, ↓reduceIte] at hr'
        exact Or.inr ⟨hj, n, hn, hjlt, hr'⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n', hn', hjlt, hr'⟩)
      · refine ⟨n, hc1, hat_lt, ?_⟩
        rw [hread1 j]; simp
      · rw [hn] at hn'; obtain rfl := ok_inj hn'
        refine ⟨n, hc1, hjlt, ?_⟩
        rw [hread1 j]; simp [hne, hr']
  have hslot_back : ∀ j r', SlotSome mem s' j r' →
      ∃ r0, SlotSome mem s j r0 ∧ (r0 = r' ∨ (j = at_ ∧ r0 = row ∧ r' = r2)) := by
    intro j r' hs'
    rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
    · exact ⟨row, hslot', Or.inr ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨r', hs0, Or.inl rfl⟩
  have hslot_fwd : ∀ j r0, SlotSome mem s j r0 →
      SlotSome mem s' j (if j = at_ then r2 else r0) := by
    intro j r0 hs0
    by_cases hj : j = at_
    · subst hj; simp only [↓reduceIte]; exact (hslot_iff j r2).2 (Or.inl ⟨rfl, rfl⟩)
    · simp only [hj, ↓reduceIte]; exact (hslot_iff j r0).2 (Or.inr ⟨hj, hs0⟩)
  have hClk' : ClockInv mem laws config.receive_bytes key s' (l ++ [ev]) := by
    refine hci.frame [.log, .clock, .owed, .owedLen, .turn, .count, .rows] ?_ ?_
    · clock_same
      case key => change s2.key = s.key; rw [h2_key, hs1_key]
      case clockLe => change s.clock.val ≤ s2.clock.val; rw [h2_clk, hs1_clk]; exact hclk_le
      case owedStart => change s2.owed_start = s.owed_start; rw [h2_os, hs1_os]
      case deferredMask => change s2.deferred_mask = s.deferred_mask; rw [h2_dm, hs1_dm]
      case deferredAt => change s2.deferred_at = s.deferred_at; rw [h2_da, hs1_da]
    · clock_rest
      case owed_cap_pos => change 0 < ((owedLaw laws).view s2.owed).length; rw [h2_cap]; exact hci.owed_cap_pos
      case owed_cap_ok => change ((owedLaw laws).view s2.owed).length ≤ _; rw [h2_cap]; exact hci.owed_cap_ok
      case owed_start_lt =>
        change s2.owed_start.val < ((owedLaw laws).view s2.owed).length
        rw [h2_os, hs1_os, h2_cap]; exact hci.owed_start_lt
      case clock_lt_far => change s2.clock.val < seq.FAR.val; rw [h2_clk, hs1_clk]; exact TcpLayerStepClock.effNow_lt_far s now hci.clock_lt_far
      case non_decreasing => exact hnd
      case clock_eq =>
        change s2.clock.val = (tcpHostForm config.receive_bytes key).latest (l ++ [ev])
        rw [h2_clk, hs1_clk, TcpLayerTopTimersReset.latest_append,
          TcpLayerTopTimersReset.latest_singleton _ _ (effNow s now).val rfl, ← hci.clock_eq]
        omega
      case host_time_le =>
        intro e he ta hta
        rw [hsame] at he
        change ta ≤ s2.clock.val; rw [h2_clk, hs1_clk]
        exact le_trans (hci.host_time_le e he ta hta) hclk_le
      case owed_len_le => change s2.owed_len.val ≤ ((owedLaw laws).view s2.owed).length; rw [h2_ol, h2_cap]; omega
      case turn_bound =>
        intro n' hn' hpos
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows = ok n' at hn'
        rw [h2_rows, hc1] at hn'; obtain rfl := ok_inj hn'
        change s2.turn.val < n.val; rw [h2_turn, hs1_turn]
        exact hci.turn_bound n hn hpos
      case row_now_le =>
        intro j r' hs'
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        change r'.now.val ≤ s2.clock.val; rw [h2_clk, hs1_clk]
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact le_trans (hci.row_now_le j r0 hs0) hclk_le
      case row_ecn_hold_clock =>
        intro j r' hs'
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        change EcnHoldClock r' s2.clock
        rw [h2_clk, hs1_clk]
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact (hci.row_ecn_hold_clock j r0 hs0).clock_mono hclk_le
        · exact EcnHoldClock.of_closed rfl
      case row_fresh_isn =>
        intro j r' hs'
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        change FreshIsnClock _ r' s2.clock
        rw [h2_clk, hs1_clk]
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact (hci.row_fresh_isn j r0 hs0).clock_mono hclk_le
        · exact FreshIsnClock.of_closed rfl
  have hQ' : HostQueueInv mem laws s' (l ++ [ev]) :=
    { owed_match := by
        refine ⟨ost', host', ?_, ?_, eraseFirstAbort_nodup_local nm ost.aborts host_nd, ?_, ?_⟩
        · change (ost.replies ++ [entry]).length = s2.owed_len.val
          rw [List.length_append, List.length_singleton, host_len, h2_ol]
        · intro k hk
          change k < s2.owed_len.val at hk; rw [h2_ol] at hk
          change ∃ item ent,
            ((owedLaw laws).view s2.owed).val[(s2.owed_start.val + k) % ((owedLaw laws).view s2.owed).length]? = some item ∧
            (ost.replies ++ [entry])[k]? = some ent ∧ OwedItemMatches item ent
          rw [h2_os, hs1_os, h2_cap]
          set cap := ((owedLaw laws).view s.owed).length
          have hidx_lt : (s.owed_start.val + k) % cap < cap := Nat.mod_lt _ hci.owed_cap_pos
          rw [h2_get _ hidx_lt]
          by_cases hk_last : k = s.owed_len.val
          · subst hk_last
            simp only [↓reduceIte]
            refine ⟨abortResetOwed ends sq tos hop ts_p ts_v ts_e, entry, rfl, ?_, hentry_m⟩
            rw [List.getElem?_append_right (by omega), host_len, Nat.sub_self]; rfl
          · have hk_lt : k < s.owed_len.val := by omega
            have hstart_lt : s.owed_start.val < cap := hci.owed_start_lt
            have hroom_lt : s.owed_len.val < cap := hroom
            have hne_mod : (s.owed_start.val + k) % cap ≠ (s.owed_start.val + s.owed_len.val) % cap := by
              intro heq
              have h1 : (s.owed_start.val + k) % cap =
                  if s.owed_start.val + k < cap then s.owed_start.val + k
                  else s.owed_start.val + k - cap := by
                split
                · exact Nat.mod_eq_of_lt (by omega)
                · have hlt2 : s.owed_start.val + k < 2 * cap := by omega
                  have hsub : s.owed_start.val + k = (s.owed_start.val + k - cap) + cap := by omega
                  conv_lhs => rw [hsub, Nat.add_mod_right]
                  exact Nat.mod_eq_of_lt (by omega)
              have h2 : (s.owed_start.val + s.owed_len.val) % cap =
                  if s.owed_start.val + s.owed_len.val < cap then s.owed_start.val + s.owed_len.val
                  else s.owed_start.val + s.owed_len.val - cap := by
                split
                · exact Nat.mod_eq_of_lt (by omega)
                · have hlt2 : s.owed_start.val + s.owed_len.val < 2 * cap := by omega
                  have hsub : s.owed_start.val + s.owed_len.val = (s.owed_start.val + s.owed_len.val - cap) + cap := by omega
                  conv_lhs => rw [hsub, Nat.add_mod_right]
                  exact Nat.mod_eq_of_lt (by omega)
              rw [h1, h2] at heq
              split at heq <;> split at heq <;> omega
            simp only [hne_mod, ↓reduceIte]
            obtain ⟨item, ent, hitem, hent, hm⟩ := host_rep k hk_lt
            refine ⟨item, ent, hitem, ?_, hm⟩
            rw [List.getElem?_append_left (by omega)]
            exact hent
        · intro nm' ent hmem
          obtain ⟨hmem_old, hne_nm⟩ := (mem_eraseFirstAbort_iff_local nm ost.aborts host_nd nm' ent).1 hmem
          obtain ⟨j, r0, e', sq', tos', hop', ts_p', ts_v', ts_e', hs0, hid, hrs0, hm⟩ := host_ab1 nm' ent hmem_old
          have hj_ne : j ≠ at_ := by
            intro heq; subst heq
            obtain ⟨_, _, _, hr0⟩ := hs0
            have hreq : r0 = row := Option.some.inj (ok_inj (hr0.symm.trans hrow_at))
            subst hreq; exact hne_nm hid.symm
          exact ⟨j, r0, e', sq', tos', hop', ts_p', ts_v', ts_e', (hslot_iff j r0).2 (Or.inr ⟨hj_ne, hs0⟩), hid, hrs0, hm⟩
        · intro j r' e' sq' tos' hop' ts_p' ts_v' ts_e' hs' hrs'
          rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨hj_ne, hs0⟩
          · cases hrs'
          · obtain ⟨ent, hent_mem, hm⟩ := host_ab2 j r' e' sq' tos' hop' ts_p' ts_v' ts_e' hs0 hrs'
            have hne_nm : slotRecordId j r' ≠ nm := fun heq =>
              hj_ne (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
            exact ⟨ent, (mem_eraseFirstAbort_iff_local nm ost.aborts host_nd _ ent).2 ⟨hent_mem, hne_nm⟩, hm⟩
      deferred_rows_sync := by
        rintro ⟨j, r', hs', hst, hbit⟩
        change (s2.deferred_mask &&& DEFERRED_ROWS) ≠ 0#u8; rw [h2_dm, hs1_dm]
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact absurd rfl hst
        · exact hq.deferred_rows_sync ⟨j, r', hs0, hst, hbit⟩
      deferred_row_logged := fun j r' hs' hst hbit => by
        change CallsEv.deferred s2.deferred_at.val (slotRecordId j r') ∈ l ++ [ev]
        rw [h2_da, hs1_da]
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact absurd rfl hst
        · exact List.mem_append_left _ (hq.deferred_row_logged j r' hs0 hst hbit)
      deferred_tw_live := fun j r' hs' hst hbit => by
        change TcpLayerTopInv.DeferredTwLive s2.deferred_at r'
        rw [h2_da, hs1_da]
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact absurd rfl hst
        · deferred_tw (hq.deferred_tw_live j r' hs0 hst hbit)
      deferred_owed_imp := fun _ => by change 0 < s2.owed_len.val; rw [h2_ol]; omega
      deferred_mask_bits := by
        change (s2.deferred_mask &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8
        rw [h2_dm, hs1_dm]; exact hq.deferred_mask_bits
      deferred_at_far := fun h0 => by
        change s2.deferred_mask = 0#u8 at h0; rw [h2_dm, hs1_dm] at h0
        change s2.deferred_at = seq.FAR; rw [h2_da, hs1_da]; exact hq.deferred_at_far h0
      reports_owed_sound := fun hr j r' hs' => by
        change s2.reports_owed = false at hr; rw [h2_ro, hs1_ro] at hr
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact hq.reports_owed_sound hr j r0 hs0
      advice_owed_sound := fun ha j r' hs' => by
        change s2.advice_owed = false at ha; rw [h2_ao, hs1_ao] at ha
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact hq.advice_owed_sound ha j r0 hs0
      pending_reports_match := by
        obtain ⟨hndp, hp2, hp3⟩ := hprs_rest
        refine ⟨prs, hprs', hndp, fun j r' hs' => by
            obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
            rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact hp2 j r0 hs0,
          fun nm' r => by
            rw [hp3 nm' r]
            constructor
            · rintro ⟨j, r0, hs0, hid, hr⟩
              refine ⟨j, if j = at_ then r2 else r0, hslot_fwd j r0 hs0, ?_, ?_⟩
              · split
                · rename_i hj; subst hj
                  obtain ⟨_, _, _, hr0⟩ := hs0
                  have hreq : r0 = row := Option.some.inj (ok_inj (hr0.symm.trans hrow_at))
                  subst hreq; exact hid
                · exact hid
              · split
                · rename_i hj; subst hj
                  obtain ⟨_, _, _, hr0⟩ := hs0
                  have hreq : r0 = row := Option.some.inj (ok_inj (hr0.symm.trans hrow_at))
                  subst hreq; exact hr
                · exact hr
            · rintro ⟨j, r', hs', hid, hr⟩
              obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
              rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact ⟨j, r0, hs0, hid, hr⟩⟩ }
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs := by rw [hsame]; exact hR
  have hact_back : ∀ j r' inc, ActiveRowInc mem laws s' cs (l ++ [ev]) j r' inc →
      ActiveRowInc mem laws s cs l j r' inc := by
    intro j r' inc ⟨hs', hst, hlast, hm⟩
    rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
    · exact absurd rfl hst
    · exact ⟨hs0, hst, hlast, rmi_same_host_local _ _ hsame.symm hm⟩
  have hRows' : RowsInv mem laws config key s' cs (l ++ [ev]) :=
    { count_ok := ⟨n, by change mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows = ok n; rw [h2_rows]; exact hc1, hcfg⟩
      gen_mono := fun j r' g hs' hg => by
        rw [hsame] at hg
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact hRows.gen_mono j r0 g hs0 hg
      cold_mask_sound := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.cold_mask_sound j r0 hs0
        · simpa [r2, ColdMaskSound, coldTx, coldRx, hclosed] using hRows.cold_mask_sound j r0 hs0
      live_no_reset := fun j r' hs' hne => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact absurd rfl hne
        · exact hRows.live_no_reset j r' hs0 hne
      live_no_close_report := fun j r' hs' hne => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact absurd rfl hne
        · exact hRows.live_no_close_report j r' hs0 hne
      est_fin_none := fun j r' hs' => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · intro established; cases established
        · exact hRows.est_fin_none j r' hs0
      est_recv_fin := fun j r' hs' => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · intro established; cases established
        · exact hRows.est_recv_fin j r' hs0
      rx_shift_eq := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact hRows.rx_shift_eq j r0 hs0
      retrans_limits_wf := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact hRows.retrans_limits_wf j r0 hs0
      syn_una_iss_sync := fun j r' hs' hft => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact False.elim hft
        · exact hRows.syn_una_iss_sync j r' hs0 hft
      ts_offset_sync := fun j r' hs' hft => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact False.elim hft
        · exact hRows.ts_offset_sync j r' hs0 hft
      receive_shift_sync := fun j r' hs' hft => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact False.elim hft
        · exact hRows.receive_shift_sync j r' hs0 hft
      pre_sync_clean := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.pre_sync_clean j r0 hs0
        · simpa [r2, hclosed] using hRows.pre_sync_clean j r0 hs0
      send_max_le_buf := fun j r' hs' hft => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact False.elim hft
        · exact hRows.send_max_le_buf j r' hs0 hft
      reopen_no_syn_data := fun nm' hnm' => by rw [hsame] at hnm'; exact hRows.reopen_no_syn_data nm' hnm'
      listen_start_clean := fun nm' hnm' => by rw [hsame] at hnm'; exact hRows.listen_start_clean nm' hnm'
      all_syns_ws := fun nm' hnm' => by rw [hsame] at hnm'; exact hRows.all_syns_ws nm' hnm'
      slot_wf := fun j r' hs' => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hcl, _, _⟩ := hRows.slot_wf j row hslot'
          obtain ⟨_, htim, hcm⟩ := hcl hclosed
          refine { (hRows.slot_wf j row hslot') with
              closed := (fun _ => ⟨by simp [r2], htim, hcm⟩)
              listener := (fun hl => by cases hl)
              connected := (fun hf => False.elim hf) }
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hcl, hli, hft⟩ := hRows.slot_wf j r' hs0
          refine { (hRows.slot_wf j r' hs0) with
              listener := fun hl => ?_
              connected := fun hf => ?_ }
          · obtain ⟨a, inc, b, hm, c⟩ := hli hl; exact ⟨a, inc, b, rmi_same_host_local _ _ hsame hm, c⟩
          · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hft hf
            exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b,
              rmi_same_host_local _ _ hsame hm, c⟩
      closed_inc_ended := fun nm' hnm' inc hinc hno => by
        rw [hsame] at hnm'
        obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm' hnm' inc hinc (fun ⟨j, r0, hs0, hst, hid, hm⟩ => by
          have hj_ne : j ≠ at_ := fun heq => by
            subst heq
            obtain ⟨_, _, _, hr0⟩ := hs0
            have hreq : r0 = row := Option.some.inj (ok_inj (hr0.symm.trans hrow_at))
            subst hreq; exact hst hclosed
          exact hno ⟨j, r0, (hslot_iff j r0).2 (Or.inr ⟨hj_ne, hs0⟩), hst, hid,
            rmi_same_host_local _ _ hsame hm⟩)
        exact ⟨he1, he2, fun hrec' =>
          let ⟨ha, hf⟩ := he3 (TcpLayerTopTimersReset.recoverable_back_of_own ⟨rfl, rfl⟩ rfl
            (by rw [← hci.clock_eq]; exact hclk_le) hrec')
          ⟨TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right ha,
           TcpLayerTopRecoverable.finishedAckOkCalls_append_right hf⟩⟩
      unique_tcb := fun i j r1 r2' hij hs1 hs2 hf1 hf2 => by
        rcases (hslot_iff i r1).1 hs1 with ⟨rfl, rfl⟩ | ⟨_, hs10⟩
        · exact False.elim hf1
        · rcases (hslot_iff j r2').1 hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
          · exact False.elim hf2
          · exact hRows.unique_tcb i j r1 r2' hij hs10 hs20 hf1 hf2
      unique_listen := fun i j r1 r2' hij hs1 hs2 hl1 hl2 hp' => by
        rcases (hslot_iff i r1).1 hs1 with ⟨rfl, rfl⟩ | ⟨_, hs10⟩
        · cases hl1
        · rcases (hslot_iff j r2').1 hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
          · cases hl2
          · exact hRows.unique_listen i j r1 r2' hij hs10 hs20 hl1 hl2 hp'
      reopen_saved_sync := fun j r' inc ha htw =>
        hRows.reopen_saved_sync j r' inc (hact_back j r' inc ha) htw }
  have hnb' : NotBeforeInv mem laws s' cs (l ++ [ev]) :=
    { rto_floor := fun j r' inc ha => hnb.rto_floor j r' inc (hact_back j r' inc ha)
      persist_floor := fun j r' inc ha => hnb.persist_floor j r' inc (hact_back j r' inc ha)
      persist_at_una := fun j r' inc ha =>
        (hnb.persist_at_una j r' inc (hact_back j r' inc ha)).clock_mono
          (by change s.clock.val ≤ s2.clock.val; rw [h2_clk, hs1_clk]; exact hclk_le)
      time_wait_exact := fun j r' inc ha => hnb.time_wait_exact j r' inc (hact_back j r' inc ha)
      time_wait_only := fun j r' hs' hne => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.time_wait_only j r0 hs0 hne
        · exact hnb.time_wait_only j r0 hs0 (by rw [hclosed]; intro h0; cases h0)
      user_timeout_valid := fun j r' hs' hne => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.user_timeout_valid j r0 hs0 hne
        · simpa [r2, hclosed, HasFourTuple] using hnb.user_timeout_valid j r0 hs0 hne
      idle_positive_and_eligible := fun j r' hs' hne => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.idle_positive_and_eligible j r0 hs0 hne
        · simpa [r2, hclosed, IdleEligibleOrUserTimeoutActive] using hnb.idle_positive_and_eligible j r0 hs0 hne
      idle_deadlines_exact := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.idle_deadlines_exact j r0 hs0
        · simpa [KaOwedDue, r2, hclosed, TcpLayerTopInv.keepAliveDeadline, TcpLayerTopInv.userTimeoutDeadline] using
            hnb.idle_deadlines_exact j r0 hs0
      rtt_min_floor := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact hnb.rtt_min_floor j r0 hs0
      timers_wake_eq := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact hnb.timers_wake_eq j r0 hs0 }
  have hdue' : DueInv mem laws s' cs (l ++ [ev]) :=
    { owed_conn_replies := fun j r' inc ha => hdue.owed_conn_replies j r' inc (hact_back j r' inc ha)
      active_open_syn_due := fun j r' inc ha hst hnx =>
        (hdue.active_open_syn_due j r' inc (hact_back j r' inc ha) hst hnx).imp id
          (fun ⟨hu, hr⟩ => ⟨hu, hr.imp id (fun hf => by
            change seq.FAR.val ≤ s2.clock.val + max 1000 r'.rtt.rto.val; rw [h2_clk, hs1_clk]; omega)⟩)
      ack_deadline_armed := fun j r' inc idx rx ha hrx hneed hnot => by
        obtain ⟨h1, h2, h3, hr⟩ := hdue.ack_deadline_armed j r' inc idx rx (hact_back j r' inc ha) hrx hneed hnot
        refine ⟨h1, h2, h3, ?_⟩
        rcases hr with ha1 | ⟨hb1, hb2, hdef | hclk⟩ | hc1
        · exact Or.inl ha1
        · exact Or.inr (Or.inl ⟨hb1, hb2, Or.inl (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)⟩)
        · exact Or.inr (Or.inl ⟨hb1, hb2, Or.inr (by change rx.t + TcpProtoSpec.ackDelayMs ≤ s2.clock.val; rw [h2_clk, hs1_clk]; omega)⟩)
        · exact Or.inr (Or.inr hc1)
      unacked_rto_armed := fun j r' inc t0 ha ht0 => by
        obtain ⟨hlt, hr⟩ := hdue.unacked_rto_armed j r' inc t0 (hact_back j r' inc ha) ht0
        change r'.send.una.val < r'.send.max.val ∧
          (RowReadyOrDeferred r' ∨ r'.timers.retransmit ≠ seq.FAR ∨
            RtoProgressClock r' s2.clock)
        rw [h2_clk, hs1_clk]
        exact ⟨hlt, hr.imp id (fun h => h.imp id (fun hf => hf.clock_mono hclk_le))⟩
      unacked_retransmit_armed := fun j r' inc ha hlt => by
        have hr := hdue.unacked_retransmit_armed j r' inc (hact_back j r' inc ha) hlt
        change r'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock r' s2.clock ∨
          r'.state = .Listen
        rw [h2_clk, hs1_clk]
        exact hr.imp id (fun h => h.imp (fun hf => hf.clock_mono hclk_le) id)
      zwp_armed := fun j r' inc bb ha hpw hlen => by
        obtain ⟨hz1, hz2⟩ := hdue.zwp_armed j r' inc bb (hact_back j r' inc ha) hpw hlen
        change (r'.send.una = r'.send.next →
            RowReadyOrDeferred r' ∨ r'.timers.persist ≠ seq.FAR ∨
              (r'.send.una.val < r'.send.max.val ∧ r'.timers.retransmit ≠ seq.FAR) ∨
              RtoProgressClock r' s2.clock) ∧
          (r'.send.una.val < r'.send.next.val →
            RowReadyOrDeferred r' ∨ r'.timers.retransmit ≠ seq.FAR ∨
              RtoProgressClock r' s2.clock)
        rw [h2_clk, hs1_clk]
        exact ⟨fun he => (hz1 he).imp id (fun h => h.imp id (fun h2 => h2.imp id (fun hf => hf.clock_mono hclk_le))),
               fun hl => (hz2 hl).imp id (fun h => h.imp id (fun hf => hf.clock_mono hclk_le))⟩
      fin_queued_progress := fun j r' inc ha hfin =>
        (hdue.fin_queued_progress j r' inc (hact_back j r' inc ha) hfin).imp id
          (fun h => h.imp id (fun h2 => h2.imp id (fun hf => by
            change seq.FAR.val ≤ s2.clock.val + max 1000 r'.rtt.rto.val; rw [h2_clk, hs1_clk]; omega)))
      fin_queued_ready := fun j r' inc ha => hdue.fin_queued_ready j r' inc (hact_back j r' inc ha)
      unsent_progress := fun j r' inc ha hft hns hbuf huna =>
        (hdue.unsent_progress j r' inc (hact_back j r' inc ha) hft hns hbuf huna).imp id
          (fun h => h.imp id (fun hf => by
            change seq.FAR.val ≤ s2.clock.val + max 1000 r'.rtt.rto.val; rw [h2_clk, hs1_clk]; omega))
      pending_reset_tracked := fun j r' hs' hne => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact absurd rfl hne
        · exact hdue.pending_reset_tracked j r' hs0 hne
      pending_report_pullable := fun j r' inc ha hnp => by
        change r'.reports.pending = true ∧ s2.reports_owed = true
        rw [h2_ro, hs1_ro]
        exact hdue.pending_report_pullable j r' inc (hact_back j r' inc ha) hnp }
  have hRec' : RecordsInv laws s' cs :=
    recordsInv_gone (row' := r2) hRec
      (by change mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows = _; rw [h2_rows, hc1, hn])
      (fun j hj => by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j = _
        rw [h2_rows, hread1 j]; simp [hj])
      hslot'
      (by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows at_ = _; rw [h2_rows, hread1 at_]; simp)
      (by simp [r2, hclosed, HasFourTuple])
      (fun _ _ => rfl)
  have hAt : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) [ev] := by
    intro e he t' ht'
    simp only [List.mem_singleton] at he; subst he
    rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]; exact (Option.some.inj ht').symm
  have hOnTime : OnTime (tcpHostForm config.receive_bytes key) l [ev]
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
    rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]
    exact TcpLayerTopRecoverable.onTime_of_rel_same_host hci hClk' hQ' hR hRows hRows' hsame hclk_le
      (by change s2.clock.val ≤ (effNow s now).val; rw [h2_clk, hs1_clk]) hKept'.allowed.2.2.2.2.1
  refine ⟨s', [ev], hoffer, rfl,
    by change 0 < s2.owed_len.val; rw [h2_ol]; omega,
    h2_clk.trans hs1_clk, h2_dm.trans hs1_dm, h2_da.trans hs1_da,
    ⟨hKept', hClk', hQ', ⟨cs, hR', ⟨hRows', hRec'⟩, hnb', hdue'⟩,
      hsame.symm ▸ H.no_wire_close, hsame.symm ▸ H.no_rtt_cleared, hsame.symm ▸ H.open_first⟩,
    hAt, hOnTime, ?_⟩
  change Slice.index_usize ((owedLaw laws).view s2.owed) s2.owed_start = _
  rw [ho1, ho1_eq]

/-- `TcpTopInvPlus` lift of `TcpLayerTopTimersProgressWrap.offer_tail_reset_or_quiet_records`. -/
theorem offer_tail_reset_or_quiet_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (H : TcpTopInvPlus mem laws config key s l h) (slot : SlotSome mem s i row)
    (writer : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back))
    (quiet : row.owes = false ∨ row.reset ≠ .None) :
    let r := tcpHostForm config.receive_bytes key
    ∃ length after es, TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back = ok (length, after) ∧
      TcpTopInvPlus mem laws config key after (l ++ es) h ∧ r.At (r.clock l now) es ∧
      OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨count, counted, inside, read⟩ := slot
  let written : Tcp M Bf Rn Rw Ow := { s with rows := back (some row) }
  have observed : TcpLayerTopDataGeneralDefs.TcpObsEq mem written s := by
    obtain ⟨sameCount, writeReads⟩ := laws.rows.2.1 s.rows i row back writer row
    refine ⟨rfl, sameCount, fun j => ?_⟩
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row)) j = _
    rw [writeReads j]
    split
    · rename_i same; simpa only [same] using read.symm
    · rfl
  have kept := tcpTopInvPlus_of_obsEq observed H
  have emptySuffix
      (run : TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back = ok (none, written)) :
      ∃ length after es, TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back = ok (length, after) ∧
        TcpTopInvPlus mem laws config key after (l ++ es) h ∧ r.At (r.clock l now) es ∧
        OnTime r l es (r.clock l now) (r.clock l now) := by
    refine ⟨none, written, [], run, by simpa only [List.append_nil] using kept, ?_, ?_⟩
    · intro e member; exact (List.not_mem_nil member).elim
    · intro recoverable; simpa only [List.append_nil] using recoverable
  cases owes : row.owes with
  | false =>
    apply emptySuffix
    simp only [TcpLayerTopTimersProgress.offerTail, owes, Bool.false_eq_true, ↓reduceIte]
    rfl
  | true =>
    have reset := quiet.resolve_left (by simp [owes])
    cases shape : row.reset with
    | None => exact (reset shape).elim
    | Owed ends sequence tos hop present value echo =>
      have native : TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back =
          Tcp.offer_reset mem written i (TcpLayerStepClock.clockAt now) := by
        unfold TcpLayerTopTimersProgress.offerTail
        simp only [owes, shape, ↓reduceIte, bind_ok, uncurry_apply_pair, Bool.false_eq_true]
        have restored : ({ row with owes := true, reset := .Owed ends sequence tos hop present value echo } :
            conn.Conn Bf Rn) = row := by rw [← shape, ← owes]
        rw [restored]
      by_cases room : s.owed_len.val < ((owedLaw laws).view s.owed).length
      · have presentSlot : SlotSome mem written i row :=
          ⟨count, observed.2.1.trans counted, inside, (observed.2.2 i).trans read⟩
        obtain ⟨after, events, run, _, _, _, _, _, related, atNow, timely, _⟩ :=
          offer_reset_plus now i row ends sequence tos hop present value echo
            kept presentSlot shape room
        exact ⟨some _, after, events, native.trans run, related, atNow, timely⟩
      · have capacity := H.clock_inv.owed_len_le
        have full : written.owed_len = Slice.len ((owedLaw laws).view written.owed) := by
          apply UScalar.eq_of_val_eq
          rw [Slice.len_val]
          change s.owed_len.val = ((owedLaw laws).view s.owed).length
          omega
        have hfull_run : Tcp.offer_reset mem written i (TcpLayerStepClock.clockAt now) = ok (none, written) := by
          unfold Tcp.offer_reset
          rw [(owedLaw laws).as_ref, bind_ok]
          have enough : written.owed_len ≥ Slice.len ((owedLaw laws).view written.owed) := by rw [full]
          simp only [enough, ↓reduceIte]
        exact emptySuffix (native.trans hfull_run)

end ResetLifecycle

#print axioms offer_reset_plus

#print axioms offer_tail_reset_or_quiet_plus

end TcpLayerTopRowsInvPlusPrepare
