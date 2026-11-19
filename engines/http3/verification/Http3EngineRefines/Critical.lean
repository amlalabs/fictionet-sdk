import Http3EngineRefines.Opened

/-! # A critical stream the provider opened

Both sides of `prepare_critical_opened` (`CoreStep.opened`, `startup`):
RFC 9114 sections 6.2.1 and 7.2.4.2 and RFC 9204 section 4.2. The control
stream's type and SETTINGS go ahead of everything queued; a QPACK stream's
type goes last. The row's room comes from `Core.localRows`: a missing
critical stream holds one of the three local slots. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

instance freshUniDecidable (c : Http3Engine.Config) (a : Http3Engine.Connection) (id : Nat) :
    Decidable (Http3Engine.FreshUni c a id) := by
  unfold Http3Engine.FreshUni Http3Engine.VarInt; infer_instance

theorem fresh_uni_spec (h : Core c s a) (w : U64) :
    Http3.fresh_uni s w = ok (decide (Http3Engine.FreshUni c a w.val)) := by
  obtain ⟨m4, hm4, hm4v⟩ := u64_rem4 w
  have hrole := h.config.role
  have hav := h.availableUni
  unfold Http3.fresh_uni
  simp only [client_spec, absent_spec h, holds_stream_spec, hm4, bind_ok]
  cases hr : s.config.role
  · simp only [role, hr] at hrole
    simp only [role, decide_true, ↓reduceIte, bind_ok, ok.injEq]
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      Http3Engine.FreshUni, hrole, ↓reduceIte, (varint_le w), u64_eq, hm4v, hav]
    cases s.available_uni <;> simp
  · simp only [role, hr] at hrole
    simp only [role, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, ok.injEq]
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      Http3Engine.FreshUni, hrole, ↓reduceIte, (varint_le w), u64_eq, hm4v, hav]
    cases s.available_uni <;> simp

/-- A fresh local unidirectional identity is a local stream identity. -/
theorem fresh_local {id : Nat} (fresh : Http3Engine.FreshUni c a id) : Http3Engine.localStreamId c id = true := by
  obtain ⟨_, _, _, hm⟩ := fresh
  unfold Http3Engine.localStreamId
  by_cases hc : c.role = .client <;> simp only [hc, ↓reduceIte] at hm ⊢ <;> simp <;> omega

/-- Room for one more row while a critical stream is missing: the local
rows and the missing critical streams fill three slots. -/
theorem local_room (h : Core c s a) (rs : Entries) (hids : a.streamIds = rs.map (·.1.val))
    (miss : 1 ≤ [a.localControl, a.localEncoder, a.localDecoder].countP Option.isNone) :
    rs.length < ROWS.val := by
  have hl : rs.length = a.streamIds.length := by rw [hids, List.length_map]
  have hs := length_split c a.streamIds
  have hloc := h.localRows
  unfold Http3Engine.localRowSlots at hloc
  have hb := h.peerBound
  rw [peerRowCount_eq, peerRowCount_eq] at hb
  have hf := h.fits.rows
  rw [← h.config.maxBidirectional, ← h.config.maxUnidirectional] at hf
  omega

/-- The facts every new local critical row keeps, given how its slot and
the rows change. -/
theorem local_core (h : Core c s a) (rs : Entries) (hnd : (rs.map (·.1.val)).Nodup)
    (hids : a.streamIds = rs.map (·.1.val)) (hst : ∀ id, a.streams id = lookup rs id)
    (w : U64) (v : fictionet_engine_http3.Row) (fresh : Http3Engine.FreshUni c a w.val)
    (hk : (row v).kind = .control ∨ (row v).kind = .encoder ∨ (row v).kind = .decoder)
    (hvp : (row v).pending = [])
    (r' : fictionet_engine_http3.rows.Rows fictionet_engine_http3.Row ROWS)
    (hh : Http3Rows.Holds r' (rs ++ [(w, v)])) (slots : List (Option Nat))
    (hslots : [a.localControl, a.localEncoder, a.localDecoder].countP Option.isNone =
      slots.countP Option.isNone + 1) :
    let a' := Http3Engine.putStream a w.val (row v)
    (∃ rs, Http3Rows.Holds r' rs ∧ (rs.map (·.1.val)).Nodup ∧
      a'.streamIds = rs.map (·.1.val) ∧ ∀ id, a'.streams id = lookup rs id) ∧
    s.peer_bidi.val = Http3Engine.peerRowCount c a' true ∧
    s.peer_uni.val = Http3Engine.peerRowCount c a' false ∧
    a'.streamIds.countP (Http3Engine.localStreamId c) + slots.countP Option.isNone = 3 ∧
    (∀ id r, a'.streams id = some r → r.kind = .request → c.role = .server) ∧
    (∀ id r, a'.streams id = some r → r.kind = .request →
      id % 4 < 2 ∧ Http3Engine.localStreamId c id = false ∧ (r.receivingOpen = true → r.receiving = {} ∧ r.sending = {})) ∧
    (Http3Engine.peerRowCount c a' true ≤ c.maxBidirectional ∧
      Http3Engine.peerRowCount c a' false ≤ c.maxUnidirectional) ∧
    (∀ id r, a'.streams id = some r → Http3Engine.localStreamId c id = true →
      r.kind = .control ∨ r.kind = .encoder ∨ r.kind = .decoder) ∧
    (∀ id r, a'.streams id = some r → r.pending ≠ [] → r.kind = .request ∧ r.receivingOpen = true) ∧
    (∀ id r, a'.streams id = some r → PendingValid c r.pending) := by
  intro a'
  have hloc := fresh_local fresh
  have hw : w.val ∉ rs.map (·.1.val) := by rw [← lookup_none_iff, ← hst]; exact fresh.2.1
  have hwa : w.val ∉ a.streamIds := by rw [hids]; exact hw
  have hidsP : a'.streamIds = a.streamIds ++ [w.val] := by simp [a', Http3Engine.putStream, hwa]
  have hput : ∀ id, a'.streams id = if id = w.val then some (row v) else a.streams id := fun id => rfl
  have hnotreq : (row v).kind ≠ .request := by rcases hk with e | e | e <;> rw [e] <;> decide
  have hpeer : ∀ bid : Bool, (a.streamIds ++ [w.val]).countP (peerPred c bid) =
      a.streamIds.countP (peerPred c bid) := by
    intro bid; rw [List.countP_append]; simp [peerPred, hloc]
  have hloc0 := h.localRows
  unfold Http3Engine.localRowSlots at hloc0
  have hb := h.peerBound
  rw [peerRowCount_eq, peerRowCount_eq] at hb
  have hpb0 := h.peerBidi
  have hpu0 := h.peerUni
  rw [peerRowCount_eq] at hpb0 hpu0
  refine ⟨⟨rs ++ [(w, v)], hh,
      by have := List.Nodup.concat hw hnd; simpa [List.concat_eq_append] using this,
      by rw [hidsP, hids]; simp,
      fun id => by
        rw [lookup_append rs w v hw id, hput]
        by_cases hx : id = w.val
        · simp [hx]
        · simp [hx, hst]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [peerRowCount_eq, hidsP, hpeer]; exact hpb0
  · rw [peerRowCount_eq, hidsP, hpeer]; exact hpu0
  · rw [hidsP, List.countP_append]; simp [hloc]; omega
  · intro id r hs hkr
    rw [hput] at hs
    by_cases hx : id = w.val
    · simp only [hx, ↓reduceIte, Option.some.injEq] at hs; subst hs; exact absurd hkr hnotreq
    · simp only [hx, ↓reduceIte] at hs; exact h.clientRequests id r hs hkr
  · intro id r hs hkr
    rw [hput] at hs
    by_cases hx : id = w.val
    · simp only [hx, ↓reduceIte, Option.some.injEq] at hs; subst hs; exact absurd hkr hnotreq
    · simp only [hx, ↓reduceIte] at hs; exact h.requestsOpen id r hs hkr
  · rw [peerRowCount_eq, peerRowCount_eq, hidsP, hpeer, hpeer]; exact hb
  · intro id r hs hl
    rw [hput] at hs
    by_cases hx : id = w.val
    · simp only [hx, ↓reduceIte, Option.some.injEq] at hs; subst hs; exact hk
    · simp only [hx, ↓reduceIte] at hs; exact h.localCritical id r hs hl
  · intro id r hs hp
    rw [hput] at hs
    by_cases hx : id = w.val
    · simp only [hx, ↓reduceIte, Option.some.injEq] at hs; subst hs; exact absurd hvp hp
    · simp only [hx, ↓reduceIte] at hs; exact h.pendingRows id r hs hp
  · intro id r hs
    rw [hput] at hs
    by_cases hx : id = w.val
    · simp only [hx, ↓reduceIte, Option.some.injEq] at hs; subst hs; rw [hvp]; exact pendingValid_nil c
    · simp only [hx, ↓reduceIte] at hs; exact h.pendingValid id r hs

/-- The row of a local critical stream. -/
def criticalRow : fictionet_engine_http3.Critical → fictionet_engine_http3.Row
  | .Control => ⟨.Control, true, false, true, true, false, false, false, false, .Empty, .Initial⟩
  | .Encoder => ⟨.Encoder, true, false, true, false, false, false, false, false, .Empty, .Initial⟩
  | .Decoder => ⟨.Decoder, true, false, true, false, false, false, false, false, .Empty, .Initial⟩

/-- `startup` of the control stream: its row, then its type and SETTINGS
ahead of everything queued. -/
theorem control_commit (h : Core c s a) (hn : a.restartPending = none) (w : U64)
    (fresh : Http3Engine.FreshUni c a w.val) (miss : a.localControl = none)
    (fit : Output.applicationCharge (Http3Engine.startup c a .control w.val).lower ≤ (capacity s.config).lower ∧
      Output.mandatoryCharge (Http3Engine.startup c a .control w.val).lower + Output.deferred a ≤
        (capacity s.config).mandatory ∧
      Output.applicationItems (Http3Engine.startup c a .control w.val).lower ≤ (capacity s.config).lowerItems) :
    ∃ s', Http3.startup s .Control w = ok s' ∧ s'.config = s.config ∧
      Core c s' (Http3Engine.startup c a .control w.val) := by
  obtain ⟨rs, hrs, hnd, hids, hst⟩ := h.rowsHeld
  have room := local_room h rs hids (by simp [miss])
  obtain ⟨r', hr', hh⟩ := Http3Rows.push_spec fictionet_engine_http3.Row.Insts.CoreMarkerCopy s.rows rs hrs w (criticalRow .Control) room
      (by rw [← lookup_none_iff, ← hst]; exact fresh.2.1)
  obtain ⟨hrows, hpb, hpu, hlr, hcr, hro, hpbd, hlc, hpe, hpv⟩ := local_core h rs hnd hids hst w
    (criticalRow .Control) fresh (Or.inl rfl) rfl r' hh [some w.val, a.localEncoder, a.localDecoder]
    (by simp [miss])
  have h1 : Core c { s with opening := none, local_control := some w, rows := r' }
      (Http3Engine.putStream { a with opening := none, localControl := some w.val } w.val
        (row (criticalRow .Control))) :=
    { h with
      opening := rfl
      localControl := rfl
      rowsHeld := hrows
      peerBidi := hpb
      peerUni := hpu
      localRows := hlr
      clientRequests := hcr
      requestsOpen := hro
      peerBound := hpbd
      localCritical := hlc
      pendingRows := hpe
      pendingValid := hpv
      openingTicket := fun r hr => by cases hr
      unfilled := by unfilled_of h.unfilled }
  obtain ⟨hb, hnb⟩ := no_barriers h hn
  have hlo : (Http3Engine.startup c a .control w.val).lower =
      lower c (.Prefix w .Control) :: lower c (.Settings w) :: a.lower := by
    simp [Http3Engine.startup, hb, hnb, h.unfilled.deferred, lower, critical, Http3Engine.Critical.type]
  rw [hlo] at fit
  have fit1 : Output.applicationCharge (lower c (.Settings w) :: a.lower) ≤ (capacity s.config).lower ∧
      Output.mandatoryCharge (lower c (.Settings w) :: a.lower) + Output.deferred a ≤ (capacity s.config).mandatory ∧
      Output.applicationItems (lower c (.Settings w) :: a.lower) ≤ (capacity s.config).lowerItems := by
    have hp : Output.Mandatory (lower c (.Prefix w .Control)) = true := rfl
    have f := fit
    rw [app_cons, man_cons, items_cons, hp] at f
    simp only [↓reduceIte, Nat.zero_add] at f
    exact ⟨f.1, by omega, f.2.2⟩
  obtain ⟨s2, hs2, hc2, h2⟩ := command_first_core h1 (.Settings w) fit1 rfl
  obtain ⟨s3, hs3, hc3, h3⟩ := command_first_core h2 (.Prefix w .Control) (by rw [hc2]; exact fit) rfl
  have hadd : Http3.add_local { s with opening := none, local_control := some w } w .Control true =
      ok { s with opening := none, local_control := some w, rows := r' } := by
    unfold Http3.add_local
    simp only [criticalRow] at hr'
    simp only [hr', bind_ok]; rfl
  refine ⟨s3, ?_, by rw [hc3, hc2], ?_⟩
  · unfold Http3.startup
    rw [hadd, bind_ok, hs2, bind_ok]; exact hs3
  · convert h3 using 1
    simp [Http3Engine.startup, hb, hnb, h.unfilled.deferred, Http3Engine.putStream, lower, critical,
      criticalRow, row, kind, Http3Engine.Critical.type, sendingOf]

/-- `startup` of a QPACK stream: its row, then its type after everything
queued. -/
theorem qpack_commit (h : Core c s a) (k : fictionet_engine_http3.Critical) (hk : k ≠ .Control) (w : U64)
    (fresh : Http3Engine.FreshUni c a w.val) (miss : Http3Engine.missingCritical a (critical k) = true)
    (fit : Output.applicationCharge (Http3Engine.startup c a (critical k) w.val).lower ≤ (capacity s.config).lower ∧
      Output.mandatoryCharge (Http3Engine.startup c a (critical k) w.val).lower + Output.deferred a ≤
        (capacity s.config).mandatory ∧
      Output.applicationItems (Http3Engine.startup c a (critical k) w.val).lower ≤ (capacity s.config).lowerItems) :
    ∃ s', Http3.startup s k w = ok s' ∧ s'.config = s.config ∧
      Core c s' (Http3Engine.startup c a (critical k) w.val) := by
  obtain ⟨rs, hrs, hnd, hids, hst⟩ := h.rowsHeld
  cases k with
  | Control => exact absurd rfl hk
  | Encoder =>
    have miss' : a.localEncoder = none := by
      simpa [Http3Engine.missingCritical, critical] using miss
    have room := local_room h rs hids (by simp [miss'])
    obtain ⟨r', hr', hh⟩ := Http3Rows.push_spec fictionet_engine_http3.Row.Insts.CoreMarkerCopy s.rows rs hrs w (criticalRow .Encoder) room
      (by rw [← lookup_none_iff, ← hst]; exact fresh.2.1)
    obtain ⟨hrows, hpb, hpu, hlr, hcr, hro, hpbd, hlc, hpe, hpv⟩ := local_core h rs hnd hids hst w
      (criticalRow .Encoder) fresh (Or.inr (Or.inl rfl)) rfl r' hh [a.localControl, some w.val, a.localDecoder]
      (by rcases hA : a.localControl <;> rcases hB : a.localEncoder <;> rcases hC : a.localDecoder <;> simp_all)
    have h1 : Core c { s with opening := none, local_encoder := some w, rows := r' }
        (Http3Engine.putStream { a with opening := none, localEncoder := some w.val } w.val
          (row (criticalRow .Encoder))) :=
      { h with
        opening := rfl
        localEncoder := rfl
        rowsHeld := hrows
        peerBidi := hpb
        peerUni := hpu
        localRows := hlr
        clientRequests := hcr
        requestsOpen := hro
        peerBound := hpbd
        localCritical := hlc
        pendingRows := hpe
        pendingValid := hpv
        openingTicket := fun r hr => by cases hr
        unfilled := by unfilled_of h.unfilled }
    have hlo : (Http3Engine.startup c a (critical .Encoder) w.val).lower = a.lower ++ [lower c (.Prefix w .Encoder)] := by
      simp [Http3Engine.startup, Http3Engine.emit, Http3Engine.putStream, lower, critical, Http3Engine.Critical.type]
    rw [hlo] at fit
    obtain ⟨s2, hs2, hc2, h2⟩ := command_core h1 (.Prefix w .Encoder) fit (fun _ => rfl)
    refine ⟨s2, ?_, hc2, ?_⟩
    · have hadd : Http3.add_local { s with opening := none, local_encoder := some w } w .Encoder false =
          ok { s with opening := none, local_encoder := some w, rows := r' } := by
        unfold Http3.add_local
        simp only [criticalRow] at hr'
        simp only [hr', bind_ok]; rfl
      simp only [Http3.startup]
      rw [hadd, bind_ok]; exact hs2
    · convert h2 using 1
      simp [Http3Engine.startup, Http3Engine.emit, Http3Engine.putStream, lower, critical, criticalRow, row, kind, sendingOf,
        Http3Engine.Critical.type]
  | Decoder =>
    have miss' : a.localDecoder = none := by
      simpa [Http3Engine.missingCritical, critical] using miss
    have room := local_room h rs hids (by simp [miss'])
    obtain ⟨r', hr', hh⟩ := Http3Rows.push_spec fictionet_engine_http3.Row.Insts.CoreMarkerCopy s.rows rs hrs w (criticalRow .Decoder) room
      (by rw [← lookup_none_iff, ← hst]; exact fresh.2.1)
    obtain ⟨hrows, hpb, hpu, hlr, hcr, hro, hpbd, hlc, hpe, hpv⟩ := local_core h rs hnd hids hst w
      (criticalRow .Decoder) fresh (Or.inr (Or.inr rfl)) rfl r' hh [a.localControl, a.localEncoder, some w.val]
      (by rcases hA : a.localControl <;> rcases hB : a.localEncoder <;> rcases hC : a.localDecoder <;> simp_all)
    have h1 : Core c { s with opening := none, local_decoder := some w, rows := r' }
        (Http3Engine.putStream { a with opening := none, localDecoder := some w.val } w.val
          (row (criticalRow .Decoder))) :=
      { h with
        opening := rfl
        localDecoder := rfl
        rowsHeld := hrows
        peerBidi := hpb
        peerUni := hpu
        localRows := hlr
        clientRequests := hcr
        requestsOpen := hro
        peerBound := hpbd
        localCritical := hlc
        pendingRows := hpe
        pendingValid := hpv
        openingTicket := fun r hr => by cases hr
        unfilled := by unfilled_of h.unfilled }
    have hlo : (Http3Engine.startup c a (critical .Decoder) w.val).lower = a.lower ++ [lower c (.Prefix w .Decoder)] := by
      simp [Http3Engine.startup, Http3Engine.emit, Http3Engine.putStream, lower, critical, Http3Engine.Critical.type]
    rw [hlo] at fit
    obtain ⟨s2, hs2, hc2, h2⟩ := command_core h1 (.Prefix w .Decoder) fit (fun _ => rfl)
    refine ⟨s2, ?_, hc2, ?_⟩
    · have hadd : Http3.add_local { s with opening := none, local_decoder := some w } w .Decoder false =
          ok { s with opening := none, local_decoder := some w, rows := r' } := by
        unfold Http3.add_local
        simp only [criticalRow] at hr'
        simp only [hr', bind_ok]; rfl
      simp only [Http3.startup]
      rw [hadd, bind_ok]; exact hs2
    · convert h2 using 1
      simp [Http3Engine.startup, Http3Engine.emit, Http3Engine.putStream, lower, critical, criticalRow, row, kind, sendingOf,
        Http3Engine.Critical.type]

theorem settings_cost (h : Core c s a) (w : U64) :
    Output.lower (lower c (.Settings w)) = 2 + s.config.settings_count.val := by
  simp [lower, Output.lower, Output.frame, h.config.settings]
  omega

/-- What `startup` queues, and what it leaves alone. -/
theorem startup_parts (h : Core c s a) (hn : a.restartPending = none) (k : fictionet_engine_http3.Critical)
    (w : U64) :
    let a' := Http3Engine.startup c a (critical k) w.val
    a'.upper = a.upper ∧ a'.deferredControl = a.deferredControl ∧ a'.qpack = a.qpack ∧
      a'.closed = a.closed ∧
      Output.applicationCharge a'.lower = Output.applicationCharge a.lower ∧
      Output.mandatoryCharge a'.lower = Output.mandatoryCharge a.lower +
        (match k with | .Control => 3 + s.config.settings_count.val | _ => 1) := by
  intro a'
  obtain ⟨hb, hnb⟩ := no_barriers h hn
  have hd := h.unfilled.deferred
  have hsc := settings_cost h w
  cases k with
  | Control =>
    have hlo : a'.lower = lower c (.Prefix w .Control) :: lower c (.Settings w) :: a.lower := by
      simp [a', Http3Engine.startup, hb, hnb, hd, lower, critical, Http3Engine.Critical.type]
    refine ⟨by simp [a', Http3Engine.startup, critical, Http3Engine.putStream],
      by simp [a', Http3Engine.startup, critical, Http3Engine.putStream, hd],
      by simp [a', Http3Engine.startup, critical, Http3Engine.putStream],
      by simp [a', Http3Engine.startup, critical, Http3Engine.putStream], ?_, ?_⟩
    · rw [hlo, app_cons, app_cons]; simp [lower, critical, Http3Engine.Critical.type, Output.Mandatory]
    · rw [hlo, man_cons, man_cons, hsc]
      simp [lower, critical, Http3Engine.Critical.type, Output.Mandatory, Output.lower]
      omega
  | Encoder =>
    have hlo : a'.lower = a.lower ++ [lower c (.Prefix w .Encoder)] := by
      simp [a', Http3Engine.startup, Http3Engine.emit, Http3Engine.putStream, lower, critical,
        Http3Engine.Critical.type]
    refine ⟨by simp [a', Http3Engine.startup, Http3Engine.emit, critical, Http3Engine.putStream],
      by simp [a', Http3Engine.startup, Http3Engine.emit, critical, Http3Engine.putStream],
      by simp [a', Http3Engine.startup, Http3Engine.emit, critical, Http3Engine.putStream],
      by simp [a', Http3Engine.startup, Http3Engine.emit, critical, Http3Engine.putStream], ?_, ?_⟩
    · rw [hlo, app_snoc]; simp [lower, critical, Http3Engine.Critical.type, Output.Mandatory]
    · rw [hlo, man_snoc]; simp [lower, critical, Http3Engine.Critical.type, Output.Mandatory, Output.lower]
  | Decoder =>
    have hlo : a'.lower = a.lower ++ [lower c (.Prefix w .Decoder)] := by
      simp [a', Http3Engine.startup, Http3Engine.emit, Http3Engine.putStream, lower, critical,
        Http3Engine.Critical.type]
    refine ⟨by simp [a', Http3Engine.startup, Http3Engine.emit, critical, Http3Engine.putStream],
      by simp [a', Http3Engine.startup, Http3Engine.emit, critical, Http3Engine.putStream],
      by simp [a', Http3Engine.startup, Http3Engine.emit, critical, Http3Engine.putStream],
      by simp [a', Http3Engine.startup, Http3Engine.emit, critical, Http3Engine.putStream], ?_, ?_⟩
    · rw [hlo, app_snoc]; simp [lower, critical, Http3Engine.Critical.type, Output.Mandatory]
    · rw [hlo, man_snoc]; simp [lower, critical, Http3Engine.Critical.type, Output.Mandatory, Output.lower]

/-- Startup queues only mandatory commands. -/
theorem startup_items (h : Core c s a) (hn : a.restartPending = none) (k : fictionet_engine_http3.Critical)
    (w : U64) :
    Output.applicationItems (Http3Engine.startup c a (critical k) w.val).lower = Output.applicationItems a.lower := by
  obtain ⟨hb, hnb⟩ := no_barriers h hn
  have hd := h.unfilled.deferred
  cases k with
  | Control =>
    have hlo : (Http3Engine.startup c a (critical .Control) w.val).lower =
        lower c (.Prefix w .Control) :: lower c (.Settings w) :: a.lower := by
      simp [Http3Engine.startup, hb, hnb, hd, lower, critical, Http3Engine.Critical.type]
    rw [hlo, items_cons, items_cons]; simp [lower, critical, Http3Engine.Critical.type, Output.Mandatory]
  | Encoder =>
    have hlo : (Http3Engine.startup c a (critical .Encoder) w.val).lower = a.lower ++ [lower c (.Prefix w .Encoder)] := by
      simp [Http3Engine.startup, Http3Engine.emit, Http3Engine.putStream, lower, critical,
        Http3Engine.Critical.type]
    rw [hlo, items_snoc]; simp [lower, critical, Http3Engine.Critical.type, Output.Mandatory]
  | Decoder =>
    have hlo : (Http3Engine.startup c a (critical .Decoder) w.val).lower = a.lower ++ [lower c (.Prefix w .Decoder)] := by
      simp [Http3Engine.startup, Http3Engine.emit, Http3Engine.putStream, lower, critical,
        Http3Engine.Critical.type]
    rw [hlo, items_snoc]; simp [lower, critical, Http3Engine.Critical.type, Output.Mandatory]

theorem startup_cost_spec (s : Engine ROWS LOWER UPPER) (k : fictionet_engine_http3.Critical)
    (hset : s.config.settings_count.val < 2 ^ 62) :
    ∃ added : U64, Http3.startup_cost s k = ok added ∧
      added.val = (match k with | .Control => 3 + s.config.settings_count.val | _ => 1) := by
  cases k with
  | Control =>
    obtain ⟨z, hz, hzv⟩ := u64_add 3#u64 s.config.settings_count (by simp; omega)
    exact ⟨z, by simp only [Http3.startup_cost, Http3.settings, bind_ok]; exact hz, by rw [hzv]; simp⟩
  | Encoder => exact ⟨1#u64, rfl, rfl⟩
  | Decoder => exact ⟨1#u64, rfl, rfl⟩

theorem critical_ticket_lt (k : fictionet_engine_http3.Critical) : (critical k).ticket < 3 := by
  cases k <;> decide

theorem critical_of_ticket_eq {k k' : Http3Engine.Critical} (e : k.ticket = k'.ticket) : k = k' := by
  cases k <;> cases k' <;> simp_all [Http3Engine.Critical.ticket]

/-- Both sides of `prepare_critical_opened`: the stream the provider
opened for the critical request in flight (`CoreStep.opened`). -/
theorem critical_opened (h : Rel c s a) (closed : a.closed = false) (k : fictionet_engine_http3.Critical)
    (r : fictionet_engine_http3.OpenRequest) (hk : r.ticket.val = (critical k).ticket) (w : U64)
    (ready : Http3Engine.InputReady c a (.opened (request r) w.val)) :
    ∃ o, Http3.prepare_critical_opened s k r w = ok o ∧ Prepared c s a (.opened (request r) w.val) o := by
  have hn : a.restartPending = none := by
    unfold Http3Engine.InputReady at ready
    cases hr : a.restartPending with
    | none => rfl
    | some _ => rw [hr] at ready; exact absurd ready (by simp)
  have hdir : fictionet_engine_http3.is_uni r.direction = ok (decide (direction r.direction = .uni)) := by
    cases hd : r.direction <;> rfl
  have hlt := critical_ticket_lt k
  -- No application allocation has a critical ticket.
  have no_alloc : ¬ Http3Engine.applicationPending a (request r).direction = some (request r) := by
    intro hp
    have := h.pendingTicket (request r) (by
      cases hd : (request r).direction <;>
        simp_all [Http3Engine.applicationPending])
    simp only [request] at this; omega
  unfold Http3.prepare_critical_opened
  simp only [holds_request_spec, hdir, missing_spec h.toCore, fresh_uni_spec h.toCore, bind_ok]
  by_cases hgo : a.opening = some (request r) ∧ (request r).epoch = a.epoch ∧ (request r).direction = .uni ∧
      Http3Engine.missingCritical a (critical k) = true ∧ Http3Engine.FreshUni c a w.val
  · obtain ⟨hop, hep, hdu, hmiss, hfresh⟩ := hgo
    have hcond : (decide (s.opening.map request = some (request r)) && decide (r.epoch = s.epoch) &&
        decide (direction r.direction = .uni) && Http3Engine.missingCritical a (critical k) &&
        decide (Http3Engine.FreshUni c a w.val)) = true := by
      have e1 : s.opening.map request = some (request r) := by rw [← h.opening]; exact hop
      have e2 : r.epoch = s.epoch := (epoch_iff h.toCore r).mpr hep
      simp [e1, e2, ← request_dir, hdu, hmiss, hfresh]
    simp only [hcond, ↓reduceIte]
    obtain ⟨b, hb, hbi⟩ := dispatched_spec h.toCore r
    rw [hb, bind_ok]
    have correlated : request r = Http3Engine.criticalRequest a (critical k) := by
      unfold Http3Engine.criticalRequest
      simp only [request] at hep hdu ⊢
      rw [← hep, hk, ← hdu]
    cases hbv : b
    · have hq : Http3Engine.Lower.requestOpen (request r) ∈ a.lower := by
        by_contra hn'; rw [← hbi] at hn'; rw [hbv] at hn'; cases hn'
      refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp)⟩
      cases hc with
      | allocated _ _ pend _ _ _ _ _ => exact no_alloc pend
      | opened _ _ _ _ _ disp _ _ => exact disp hq
    · have disp := hbi.mp hbv
      obtain ⟨parts_u, parts_d, parts_q, parts_c, parts_a, parts_m⟩ := startup_parts h.toCore hn k w
      have parts_i := startup_items h.toCore hn k w
      have hset := h.fits.settings
      obtain ⟨added, hadded, haddedv⟩ := startup_cost_spec s k hset
      rw [hadded, bind_ok]
      obtain ⟨ch, hch, hA, hM, hU⟩ := plus_mandatory_spec h added (by
        rw [haddedv]; cases k <;> simp; omega)
      have cstep := Http3Engine.CoreStep.opened (c := c) a (request r) (critical k) w.val hop correlated disp
        hmiss hfresh
      -- the owed decoder feedback goes out once the decoder stream exists
      obtain ⟨fA, fM, fU, fO, fC, _⟩ := flush_charges (Http3Engine.startup c a (critical k) w.val)
        a.qpack.feedback (k := a.qpack.decoding.insertCount) (by rw [parts_q]; exact h.unfilled.qpack)
      have hdef : Output.deferred (Http3Engine.startup c a (critical k) w.val) = Output.deferred a :=
        deferred_eq parts_d parts_q
      refine ⟨some (.Startup k w, ch), by rw [hch, bind_ok]; rfl,
        some_of h closed ready cstep (Or.inl (by rw [fC, parts_c]; exact closed))
          ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ fun bnd => ?_⟩
      · rw [fA, parts_a, hA.1, h.application]
      · rw [fM, parts_m, hdef, hM, haddedv, h.mandatory]; omega
      · rw [fU, parts_u, hU.1, h.upperCharge]
      · rw [fO]; rfl
      · rw [flush_items, parts_i, hA.2, h.applicationItems]
      · rw [fU, parts_u, hU.2, h.upperItems]
      · have fit : Output.applicationCharge (Http3Engine.startup c a (critical k) w.val).lower ≤
            (capacity s.config).lower ∧
            Output.mandatoryCharge (Http3Engine.startup c a (critical k) w.val).lower + Output.deferred a ≤
            (capacity s.config).mandatory ∧
            Output.applicationItems (Http3Engine.startup c a (critical k) w.val).lower ≤
            (capacity s.config).lowerItems := by
          have b1 := bnd.1
          have b2 := bnd.2.1
          have b5 := bnd.2.2.2.2.1
          rw [fA] at b1
          rw [fM, hdef] at b2
          rw [flush_items] at b5
          exact ⟨b1, b2, b5⟩
        have started : ∃ s1, Http3.startup s k w = ok s1 ∧ s1.config = s.config ∧
            Core c s1 (Http3Engine.startup c a (critical k) w.val) := by
          cases k with
          | Control =>
            exact control_commit h.toCore hn w hfresh (by simpa [Http3Engine.missingCritical, critical] using hmiss) fit
          | Encoder => exact qpack_commit h.toCore .Encoder (by intro e; cases e) w hfresh hmiss fit
          | Decoder => exact qpack_commit h.toCore .Decoder (by intro e; cases e) w hfresh hmiss fit
        obtain ⟨s1, hs1, hc1, h1⟩ := started
        obtain ⟨s2, hs2, hc2, _, h2⟩ := flush_core h1
          (by rw [hc1]; exact ⟨fit.2.2, by rw [hdef]; exact fit.2.1⟩)
        refine ⟨s2, ?_, by rw [hc2, hc1], h2⟩
        simp only [Http3.commit]
        rw [hs1, bind_ok]; exact hs2
  · have hcond : (decide (s.opening.map request = some (request r)) && decide (r.epoch = s.epoch) &&
        decide (direction r.direction = .uni) && Http3Engine.missingCritical a (critical k) &&
        decide (Http3Engine.FreshUni c a w.val)) = false := by
      rw [Bool.eq_false_iff]; intro hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ := hc
      exact hgo ⟨by rw [h.opening]; exact e1, (epoch_iff h.toCore r).mp e2, by rw [request_dir]; exact e3, e4, e5⟩
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp)⟩
    cases hc with
    | allocated _ _ pend _ _ _ _ _ => exact no_alloc pend
    | opened _ k' _ pend corr _ miss' fresh' =>
      have hkk : k' = critical k := by
        have := congrArg Http3Stream.OpenRequest.ticket corr
        simp only [Http3Engine.criticalRequest, request] at this
        exact (critical_of_ticket_eq (by rw [← this, hk])).symm
      subst hkk
      apply hgo
      refine ⟨pend, ?_, ?_, miss', fresh'⟩
      · have := congrArg Http3Stream.OpenRequest.epoch corr
        simpa [Http3Engine.criticalRequest] using this
      · have := congrArg Http3Stream.OpenRequest.direction corr
        simpa [Http3Engine.criticalRequest] using this

end Http3EngineRefines
