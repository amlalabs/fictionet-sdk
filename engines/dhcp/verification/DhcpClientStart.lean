import DhcpClientView
import DhcpValues
import DhcpDecode

/-! # The constructor starts in the spec's start state

`new_starts` is `Machines.Starts` for the client, over the translated
`Client.new` and stated over the spec configuration: for every
configuration the constructor returns; a client it makes stands for the
spec's start state `{}`; and it refuses only a configuration that is not
sound (`ClientConfig.Sound`), or whose collection time passes the clock
bound `LIMIT` (2^62 milliseconds, a machine-integer bridge). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

theorem limit_eq : LIMIT = ok 4611686018427387904#u64 := by
  unfold LIMIT
  rfl

theorem broadcast_val : BROADCAST.val = 4294967295 := by
  unfold BROADCAST
  rfl

theorem w8_injective_len (v : alloc.vec.Vec U8) : (octs v).length = v.val.length := by
  simp [octs]

theorem w8_lit (x : U8) (n : UInt8) : w8 x = n ↔ x = DhcpRead.toW n := DhcpRead.ofW_eq x n

/-- The octets `without_lease_codes` keeps, as the spec's filter. -/
theorem keep_w8 (x : U8) :
    (w8 x != 51 && w8 x != 58 && w8 x != 59) = (x != 51#u8 && x != 58#u8 && x != 59#u8) := by
  have h1 : w8 x = 51 ↔ x = 51#u8 := w8_lit x 51
  have h2 : w8 x = 58 ↔ x = 58#u8 := w8_lit x 58
  have h3 : w8 x = 59 ↔ x = 59#u8 := w8_lit x 59
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, h1, h2, h3]

theorem slice_len (s : Slice U8) : (Slice.len s).val = s.val.length := by simp

/-- The loop of `without_lease_codes` keeps every octet of the rest of
the list but 51, 58 and 59. -/
theorem without_loop_spec (prl : Slice U8) :
    ∀ (k : Nat) (kept : alloc.vec.Vec U8) (i : Usize),
      prl.val.length - i.val ≤ k → kept.val.length ≤ i.val →
      ∃ v, without_lease_codes_loop prl kept i = ok v ∧
        v.val.map w8 = kept.val.map w8 ++ withoutLeaseCodes ((prl.val.drop i.val).map w8) := by
  intro k
  induction k with
  | zero =>
    intro kept i hk _
    have hge : ¬ i < Slice.len prl := by
      rw [UScalar.lt_equiv, slice_len]
      omega
    refine ⟨kept, ?_, ?_⟩
    · rw [without_lease_codes_loop]
      simp only [hge, ↓reduceIte]
    · have : prl.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [this, withoutLeaseCodes]
  | succ k ih =>
    intro kept i hk hkept
    have hp := prl.property
    by_cases hi : i.val < prl.val.length
    · have hlt : i < Slice.len prl := by
        rw [UScalar.lt_equiv, slice_len]
        exact hi
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec prl i hi)
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
      have hdrop : prl.val.drop i.val = x :: prl.val.drop i2.val := by
        rw [List.drop_eq_getElem_cons hi, ← hxv, hi2']
      by_cases hkeep : (x != 51#u8 && x != 58#u8 && x != 59#u8) = true
      · obtain ⟨kept1, hpush, hpv⟩ := ok_of_spec
          (alloc.vec.Vec.push_spec kept x (by scalar_tac))
        obtain ⟨v, hv, hvv⟩ := ih kept1 i2 (by scalar_tac)
          (by simp only [hpv, List.length_append, List.length_singleton]; scalar_tac)
        refine ⟨v, ?_, ?_⟩
        · rw [without_lease_codes_loop]
          simp only [hlt, ↓reduceIte, hx, bind_ok]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hkeep)]
          simp only [hpush, bind_ok, hi2]
          exact hv
        · rw [hvv, hpv, hdrop]
          simp [withoutLeaseCodes, keep_w8, hkeep]
      · obtain ⟨v, hv, hvv⟩ := ih kept i2 (by scalar_tac) (by scalar_tac)
        refine ⟨v, ?_, ?_⟩
        · rw [without_lease_codes_loop]
          simp only [hlt, ↓reduceIte, hx, bind_ok]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hkeep)]
          simp only [bind_ok, hi2]
          exact hv
        · rw [hvv, hdrop]
          have hkeep' : (x != 51#u8 && x != 58#u8 && x != 59#u8) = false := by
            cases h : (x != 51#u8 && x != 58#u8 && x != 59#u8) with
            | true => exact absurd h hkeep
            | false => rfl
          simp [withoutLeaseCodes, keep_w8, hkeep']
    · have hge : ¬ i < Slice.len prl := by
        rw [UScalar.lt_equiv, slice_len]
        omega
      refine ⟨kept, ?_, ?_⟩
      · rw [without_lease_codes_loop]
        simp only [hge, ↓reduceIte]
      · have : prl.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
        simp [this, withoutLeaseCodes]

theorem without_lease_codes_spec (prl : Slice U8) :
    ∃ v, without_lease_codes prl = ok v ∧ v.val.map w8 = withoutLeaseCodes (prl.val.map w8) := by
  obtain ⟨v, hv, hvv⟩ := without_loop_spec prl prl.val.length (alloc.vec.Vec.new U8) 0#usize
    (by simp) (by simp)
  exact ⟨v, hv, by simpa using hvv⟩

/-! ## The fallback parameters -/

/-- The row of the first fallback parameter with code `code`, as a list
position: the count when none has it. -/
def rowOf (l : List Parameter) (code : U8) : Nat := l.findIdx fun q => q.code == code

/-- The loop of `fallback_row` from row `i`, nothing found yet, finds the
first row from `i` on with the code. -/
theorem fallback_row_loop_spec (fb : Slice Parameter) (code : U8) :
    ∀ (k : Nat) (i : Usize), fb.val.length - i.val ≤ k → i.val ≤ fb.val.length →
      ∃ r, fallback_row_loop fb code (Slice.len fb) (Slice.len fb) i = ok r ∧
        r.val = i.val + (fb.val.drop i.val).findIdx (fun q => q.code == code) := by
  have hlen : (Slice.len fb).val = fb.val.length := by simp
  intro k
  induction k with
  | zero =>
    intro i hk hle
    have hge : ¬ i < Slice.len fb := by rw [UScalar.lt_equiv, hlen]; omega
    refine ⟨Slice.len fb, by rw [fallback_row_loop]; simp only [hge, ↓reduceIte], ?_⟩
    have : fb.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [this, hlen]; simp; omega
  | succ k ih =>
    intro i hk hle
    have hp := fb.property
    by_cases hi : i.val < fb.val.length
    · have hlt : i < Slice.len fb := by rw [UScalar.lt_equiv, hlen]; exact hi
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec fb i hi)
      have hdrop : fb.val.drop i.val = x :: fb.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hxv]
      by_cases hc : x.code = code
      · refine ⟨i, ?_, ?_⟩
        · rw [fallback_row_loop]
          simp only [hlt, ↓reduceIte, hx, bind_ok, hc]
          rw [fallback_row_loop]
          simp
        · rw [hdrop, List.findIdx_cons]; simp [hc]
      · obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
          (by scalar_tac))
        have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
        obtain ⟨r, hr, hrv⟩ := ih i2 (by omega) (by omega)
        refine ⟨r, ?_, ?_⟩
        · rw [fallback_row_loop]
          simp only [hlt, ↓reduceIte, hx, bind_ok, hc, hi2]
          exact hr
        · rw [hrv, hdrop, List.findIdx_cons, hi2']; simp [hc]; omega
    · have hge : ¬ i < Slice.len fb := by rw [UScalar.lt_equiv, hlen]; omega
      refine ⟨Slice.len fb, by rw [fallback_row_loop]; simp only [hge, ↓reduceIte], ?_⟩
      have : fb.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      rw [this, hlen]; simp; omega

theorem fallback_row_spec (fb : Slice Parameter) (code : U8) :
    ∃ r, fallback_row fb code = ok r ∧ r.val = rowOf fb.val code := by
  obtain ⟨r, hr, hrv⟩ := fallback_row_loop_spec fb code fb.val.length 0#usize (by simp) (by simp)
  exact ⟨r, by unfold fallback_row; exact hr, by simpa [rowOf] using hrv⟩

/-- The spec's test of a code on a fallback parameter is the Rust's. -/
theorem code_w8 (q : Parameter) (n : UInt8) :
    ((parameter q).code == n) = (q.code == DhcpRead.toW n) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, parameter]
  exact w8_lit q.code n

/-- A row before the count is the first with the code; at the count, no
row has it. -/
theorem find_rowOf (l : List Parameter) (code : U8) :
    (rowOf l code < l.length → ∃ h : rowOf l code < l.length,
        l.find? (fun q => q.code == code) = some (l[rowOf l code]'h)) ∧
      (l.length ≤ rowOf l code → l.find? (fun q => q.code == code) = none) := by
  induction l with
  | nil => simp [rowOf]
  | cons x xs ih =>
    unfold rowOf at ih ⊢
    rw [List.findIdx_cons]
    by_cases hc : (x.code == code) = true
    · simp [hc]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.find?_cons]
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨fun h => ?_, fun h => ih2 (by omega)⟩
      obtain ⟨h', e⟩ := ih1 (by omega)
      exact ⟨by omega, by simpa using e⟩

/-- `fallback_broadcast`: a fallback parameter is a broadcast address. -/
theorem broadcast_fallback (l : List Parameter) :
    decide (rowOf l 28#u8 < l.length) = (l.map parameter).any (fun p => p.code == 28) := by
  rw [List.any_map]
  have hf : ((fun p : DhcpEngineSpec.Parameter => p.code == 28) ∘ parameter) =
      fun q => q.code == 28#u8 := by
    funext q; exact code_w8 q 28
  rw [hf]
  rcases Nat.lt_or_ge (rowOf l 28#u8) l.length with h | h
  · obtain ⟨h', e⟩ := (find_rowOf l 28#u8).1 h
    simp only [h, decide_true]
    exact (List.any_eq_true.mpr ⟨_, List.mem_of_find?_eq_some e, List.find?_some e⟩).symm
  · have e := (find_rowOf l 28#u8).2 h
    simp only [show ¬ rowOf l 28#u8 < l.length by omega, decide_false]
    rw [List.find?_eq_none] at e
    cases ha : l.any (fun q => q.code == 28#u8) with
    | false => rfl
    | true =>
      obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp ha
      exact absurd hp (e x hx)

/-- `first_mask` is the subnet mask among the fallback parameters. -/
theorem first_mask_spec (fb : Slice Parameter) :
    ∃ m, first_mask fb = ok m ∧ m.map w32 = fallbackMask (fb.val.map parameter) := by
  obtain ⟨r, hr, hrv⟩ := fallback_row_spec fb 1#u8
  have hlen : (Slice.len fb).val = fb.val.length := by simp
  have hf : ((fun p : DhcpEngineSpec.Parameter => p.code == 1) ∘ parameter) =
      fun q => q.code == 1#u8 := by
    funext q; exact code_w8 q 1
  unfold first_mask fallbackMask
  simp only [hr, bind_ok]
  rw [List.find?_map, hf]
  by_cases hge : r ≥ Slice.len fb
  · simp only [hge, ↓reduceIte]
    have hge' : fb.val.length ≤ rowOf fb.val 1#u8 := by
      rw [← hrv, ← hlen]; exact (UScalar.le_equiv _ _).mp hge
    rw [(find_rowOf fb.val 1#u8).2 hge']
    exact ⟨none, rfl, rfl⟩
  · simp only [hge, ↓reduceIte]
    have hlt : r.val < fb.val.length := by
      have := (UScalar.le_equiv _ _).not.mp hge; rw [hlen] at this; omega
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec fb r hlt)
    simp only [hx, bind_ok]
    obtain ⟨h', e⟩ := (find_rowOf fb.val 1#u8).1 (by rw [← hrv]; exact hlt)
    rw [e]
    have hxr : fb.val[rowOf fb.val 1#u8]'h' = x := by
      rw [hxv]; simp [← hrv]
    rw [hxr]
    cases hv : x.value <;> simp [parameter, value, hv]

/-- A sound configuration within the clock bound passes the constructor's
check. -/
theorem sound_true {OFFERS OUT : Usize} {cfg : ClientConfig}
    {c : DhcpEngineSpec.ClientConfig} (hc : Corresponds OFFERS OUT cfg c) (hs : c.Sound)
    (hl : cfg.collect_milliseconds.val ≤ 4611686018427387904) :
    sound cfg OUT = ok true := by
  obtain ⟨hhw, hcid, hcan, hmax, hatt, -, -, hxid, hlen, -, -, hout, hlease⟩ := hs
  have hw16 : cfg.hw_addr.val.length ≤ 16 := by
    have := hc.hwAddr ▸ hhw
    simpa [octs] using this
  have hmaxv : 576 ≤ cfg.maximum_size.val := by
    have h := hc.maximumSize ▸ hmax
    have hb := cfg.maximum_size.hmax
    simp [w16] at h
    have : (UInt16.ofNat cfg.maximum_size.val).toNat = cfg.maximum_size.val :=
      by simp
    omega
  have hattv : cfg.request_attempts.val ≠ 0 := by
    have := hc.requestAttempts ▸ hatt
    omega
  have houtv : 6 ≤ OUT.val := by
    have := hc.outputCapacity ▸ hout
    omega
  have hlimit : ¬ cfg.collect_milliseconds > 4611686018427387904#u64 := by
    intro h
    have := (UScalar.lt_equiv _ _).mp h
    simp at this
    omega
  have hn16 : ¬ alloc.vec.Vec.len cfg.hw_addr > 16#usize := by
    intro h
    have := (UScalar.lt_equiv _ _).mp h
    simp at this
    omega
  have hm : ¬ cfg.maximum_size < 576#u16 := by
    intro h
    have := (UScalar.lt_equiv _ _).mp h
    simp at this
    omega
  have ha : ¬ cfg.request_attempts = 0#u64 := by
    intro h
    rw [h] at hattv
    exact hattv rfl
  have ho : (OUT ≥ 6#usize) = True := by
    simp only [ge_iff_le, eq_iff_iff, iff_true]
    exact (UScalar.le_equiv _ _).mpr (by simpa using houtv)
  have hreuse : cfg.transaction_identifiers ≠ .Reuse := by
    intro h
    apply hxid
    rw [hc.transactionIdentifiers, h]
    rfl
  have hid : ∀ id, cfg.client_id = some id → ¬ alloc.vec.Vec.len id < 2#usize := by
    intro id h hlt
    have := (UScalar.lt_equiv _ _).mp hlt
    have h2 := hlen (octs id) (by rw [hc.clientId, h]; rfl)
    simp [octs] at h2 this
    omega
  have hleaseok : ∀ n, cfg.requested_lease = some (.Seconds n) → ¬ n = 4294967295#u32 := by
    intro n h he
    rw [hc.requestedLease, h] at hlease
    subst he
    simp [dur, DhcpEngineSpec.wireDuration] at hlease
  unfold sound
  simp only [hn16, ↓reduceIte, hm, ha, limit_eq, hlimit, bind_ok]
  by_cases hz : alloc.vec.Vec.len cfg.hw_addr = 0#usize
  · have hz' : cfg.hw_addr.val = [] := by
      have := congrArg UScalar.val hz
      simp at this
      simpa using this
    have hhwnil : c.hwAddr = [] := by rw [hc.hwAddr]; simp [octs, hz']
    have hcanf : cfg.can_receive_unconfigured_unicast = false := by
      rw [← hc.unicast]; exact hcan hhwnil
    obtain ⟨id, hsome⟩ : ∃ id, cfg.client_id = some id := by
      have := hcid hhwnil
      rw [hc.clientId] at this
      cases h : cfg.client_id with
      | none => simp [h] at this
      | some id => exact ⟨id, rfl⟩
    simp only [hz, ↓reduceIte, hcanf, Bool.false_eq_true, hsome, hid id hsome]
    cases ht : cfg.transaction_identifiers with
    | Reuse => exact absurd ht hreuse
    | Random | Sequential =>
      simp only
      cases hr : cfg.requested_lease with
      | none => simp [ho]
      | some d =>
        cases d with
        | Infinity => simp [ho]
        | Seconds n => simp [hleaseok n hr, ho]
  · simp only [hz, ↓reduceIte]
    cases hci : cfg.client_id with
    | none =>
      simp only
      cases ht : cfg.transaction_identifiers with
      | Reuse => exact absurd ht hreuse
      | Random | Sequential =>
        simp only
        cases hr : cfg.requested_lease with
        | none => simp [ho]
        | some d =>
          cases d with
          | Infinity => simp [ho]
          | Seconds n => simp [hleaseok n hr, ho]
    | some id =>
      simp only [hid id hci, ↓reduceIte]
      cases ht : cfg.transaction_identifiers with
      | Reuse => exact absurd ht hreuse
      | Random | Sequential =>
        simp only
        cases hr : cfg.requested_lease with
        | none => simp [ho]
        | some d =>
          cases d with
          | Infinity => simp [ho]
          | Seconds n => simp [hleaseok n hr, ho]

/-- The constructor's check always returns. -/
theorem sound_returns (cfg : ClientConfig) (OUT : Usize) : ∃ b, sound cfg OUT = ok b := by
  unfold sound
  simp only [limit_eq, bind_ok]
  repeat' (first | exact ⟨_, rfl⟩ | split)

/-- The client `new` builds from its configuration (with the request list
`pr` it hands back), offer rows, queue, scratch buffer, derived request
list, what it found in the fallback parameters (`fb`, `fm`) and the empty
option index `ix`. -/
def initial {B : Type} {OFFERS OUT : Usize} (cfg : ClientConfig)
    (pr fl : Option (alloc.vec.Vec U8)) (a : Array (Option (Offer B)) OFFERS)
    (q : fictionet_core.queue.Queue (Output B) OUT) (v : alloc.vec.Vec U8)
    (fb : Bool) (fm : Option U32) (ix : fictionet_proto_dhcp.dhcp.Index) :
    Client B OFFERS OUT :=
  { now := 0#u64, next_at := none, choose_at := none, phase := .Stopped, xid := 0#u32,
    last_xid := none, entropy_index := 0#u64, tries := 0#u64, started_at := 0#u64,
    request_at := 0#u64, discover_secs := 0#u16, discover_destination := BROADCAST,
    known_tried := false, discover_sent := false, reboot_rejected := false,
    inform_address := none, previous_address := none, offer_count := 0#usize, lease := none,
    candidate := none, chosen := none, remembered := none, releasing := none, release_ahead := 0#usize,
    offers := a,
    outputs := q, config := { cfg with prl := pr }, prl_filtered := fl,
    fallback_broadcast := fb, fallback_mask := fm, index := ix, scratch := v }

/-- The Rust-only bookkeeping of a new client: no DHCPRELEASE counted,
no chosen offer, every offer row empty. -/
def Blank {B : Type} {OFFERS OUT : Usize} (s : Client B OFFERS OUT) : Prop :=
  s.release_ahead = 0#usize ∧ s.chosen = none ∧
    ∀ j (hj : j < OFFERS.val), s.offers.val[j]'(by simp [s.offers.property, hj]) = none

theorem initial_related {B : Type} {OFFERS OUT : Usize}
    (msg : Received B → DhcpEngineSpec.Message) {cfg : ClientConfig}
    {c : DhcpEngineSpec.ClientConfig} (hc : Corresponds OFFERS OUT cfg c)
    {pr fl : Option (alloc.vec.Vec U8)} (hpr : pr = cfg.prl)
    (hfl : fl.map octs = c.prl.map withoutLeaseCodes)
    {a : Array (Option (Offer B)) OFFERS} (ha : ∀ j (hj : j < a.val.length), a.val[j] = none)
    {q : fictionet_core.queue.Queue (Output B) OUT} (hq : QueueProofs.Holds q [])
    {v : alloc.vec.Vec U8} (hv : v.val.length = 65507)
    {fb : Bool} (hfb : fb = decide (rowOf cfg.fallback.val 28#u8 < cfg.fallback.val.length))
    {fm : Option U32} (hfm : fm.map w32 = fallbackMask (cfg.fallback.val.map parameter))
    (ix : fictionet_proto_dhcp.dhcp.Index) :
    Related msg c (initial cfg pr fl a q v fb fm ix) {} := by
  subst hpr
  have hf := hc.fallback
  refine ⟨⟨hc, hfl, hv, ?_, ?_⟩, ?_, [], hq, ?_⟩
  · simp only [initial]; rw [hfb, hf]; exact broadcast_fallback _
  · simp only [initial]; rw [hfm, hf]
  · refine ⟨by simp [initial], fun i hi => ⟨fun h => by simp [initial] at h, fun _ => ?_⟩⟩
    exact ha i (by simpa [a.property] using hi)
  · simp [view, offers, initial, broadcast_val, w32, w16, phase]

/-- `Machines.Starts` for the client: `new` returns for every
configuration; a client it makes stands for the start state `{}`; it
refuses only a configuration that is not sound or whose collection time
passes the clock bound. -/
theorem new_starts {B : Type} (OFFERS OUT : Usize) (inst : core.convert.AsRef B (Slice U8))
    (cl : core.clone.Clone B) (msg : Received B → DhcpEngineSpec.Message)
    (cfg : ClientConfig) (c : DhcpEngineSpec.ClientConfig)
    (hc : Corresponds OFFERS OUT cfg c) :
    ∃ r, Client.new OFFERS OUT inst cl cfg = ok r ∧
      match r with
      | some s => Related msg c s {} ∧ Blank s
      | none => ¬ (c.Sound ∧ cfg.collect_milliseconds.val ≤ 4611686018427387904) := by
  unfold Client.new
  by_cases h0 : OFFERS = 0#usize
  · refine ⟨none, by rw [ite_eq_left_of_eq_true _ _ (eq_true h0)], ?_⟩
    rintro ⟨hs, -⟩
    have := hs.2.2.2.2.2.2.2.2.2.2.1
    rw [hc.offerCapacity, h0] at this
    simp at this
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
    obtain ⟨b, hb⟩ := sound_returns cfg OUT
    cases b with
    | false =>
      refine ⟨none, by simp [hb], ?_⟩
      rintro ⟨hs, hl⟩
      have := sound_true hc hs hl
      rw [this] at hb
      simp at hb
    | true =>
      have hfrom := core.array.from_fn.spec OFFERS
        (Client.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionOffer OFFERS OUT inst cl) ()
        (fun _ _ => True) (fun _ (o : Option (Offer B)) => o = none) trivial
        (fun i g _ _ => by
          simp [Client.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionOffer.call_mut])
      obtain ⟨a, ha, hnone⟩ := ok_of_spec hfrom
      obtain ⟨q, hq, hqh⟩ := QueueProofs.new_spec (Output B) OUT
      obtain ⟨v, hv, hvv⟩ := ok_of_spec (alloc.vec.from_elem_spec core.clone.CloneU8 0#u8
        fictionet_proto_dhcp.dhcp.MAX_MESSAGE (by rfl))
      have hmax : v.val.length = 65507 := by
        rw [hvv.1, List.length_replicate, DhcpDecode.max_val]
      obtain ⟨r, hr, hrv⟩ := fallback_row_spec (alloc.vec.Vec.deref cfg.fallback) 28#u8
      obtain ⟨m, hm, hmv⟩ := first_mask_spec (alloc.vec.Vec.deref cfg.fallback)
      have hfb : decide (r < alloc.vec.Vec.len cfg.fallback) =
          decide (rowOf cfg.fallback.val 28#u8 < cfg.fallback.val.length) := by
        rw [decide_eq_decide, UScalar.lt_equiv]
        simp only [alloc.vec.Vec.len_val, hrv, alloc.vec.Vec.deref]
        simp only [Slice.from_val, alloc.vec.Vec.length]
      cases hp : cfg.prl with
      | none =>
        refine ⟨some (initial cfg none none a q v (decide (r < alloc.vec.Vec.len cfg.fallback))
          m (fictionet_proto_dhcp.dhcp.Index.mk (Array.repeat 256#usize 0#u8)
            (Array.repeat 256#usize 0#u16) (Array.repeat 256#usize 0#u8))), ?_, ?_⟩
        · simp only [hb, ↓reduceIte, bind_ok, ha, hq, hv, hr, hm, fictionet_proto_dhcp.dhcp.Index.new]
          rfl
        · exact ⟨initial_related msg hc hp.symm (by rw [hc.prl, hp]; rfl) hnone hqh hmax hfb
            (by simpa [alloc.vec.Vec.deref] using hmv) _, rfl, rfl,
            fun j hj => hnone j (by simpa [a.property] using hj)⟩
      | some list =>
        obtain ⟨w, hw, hwv⟩ := without_lease_codes_spec (alloc.vec.Vec.deref list)
        refine ⟨some (initial cfg (some list) (some w) a q v
          (decide (r < alloc.vec.Vec.len cfg.fallback))
          m (fictionet_proto_dhcp.dhcp.Index.mk (Array.repeat 256#usize 0#u8)
            (Array.repeat 256#usize 0#u16) (Array.repeat 256#usize 0#u8))), ?_, ?_⟩
        · simp only [hb, ↓reduceIte, bind_ok, hw, ha, hq, hv, hr, hm, fictionet_proto_dhcp.dhcp.Index.new]
          rfl
        · refine ⟨initial_related msg hc hp.symm ?_ hnone hqh hmax hfb
            (by simpa [alloc.vec.Vec.deref] using hmv) _, rfl, rfl,
            fun j hj => hnone j (by simpa [a.property] using hj)⟩
          rw [hc.prl, hp]
          simp only [Option.map_some, octs, Option.some.injEq]
          rw [hwv]
          simp [alloc.vec.Vec.deref]

#print axioms new_starts

end DhcpClient
