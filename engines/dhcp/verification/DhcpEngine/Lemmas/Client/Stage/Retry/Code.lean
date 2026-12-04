import DhcpEngine.Lemmas.Client.Stage.Renew.Facts

/-! # A retransmission, read back from its answer

`Client.retry` picks the retransmission's 'xid' (`RetryPick`), counts the
try, marks the known server tried, moves the request time when the 'xid' is
new (`retryOrigin`), and hands the rest to `Client.retry_send`: SELECTING
first drops the offers of an old 'xid' (`Client.prepare_discover`); the
waiting phases queue their message and draw the next backoff moment
(`Client.schedule_retry`), RENEWING and REBINDING queue theirs and wait half
the time left (`Client.schedule_renewal`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientStageRenew

open DhcpClientView

section RetryCode

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The 'xid' of a retransmission (`Client.retransmission_xid`): the
outstanding one, the entropy word at the index, or the next sequential one. -/
def RetryPick (entropy : E) (c : Client B M V D W S OFFERS OUT) (x : U32) : Prop :=
  match c.config.retransmission_identifiers with
  | .Reuse => x = c.xid
  | .Random => EInst.word entropy c.entropy_index = ok x
  | .Sequential => x = U32.wrapping_add c.xid 1#u32

/-- The words a retransmission's 'xid' draws. -/
def retryDraws (c : Client B M V D W S OFFERS OUT) : Nat :=
  match c.config.retransmission_identifiers with
  | .Random => 1
  | .Sequential | .Reuse => 0

/-- When a retransmission's request counts from (`Client.retry_request_at`):
the clock when the 'xid' is new, in every phase but INFORMING. -/
def retryOrigin (c : Client B M V D W S OFFERS OUT) (x : U32) : U64 :=
  match c.phase with
  | .Selecting | .Requesting | .Rebooting | .Renewing | .Rebinding =>
    if x = c.xid then c.request_at else c.now
  | _ => c.request_at

/-- The client `Client.retry` hands to `Client.retry_send`. -/
def retryClient (c : Client B M V D W S OFFERS OUT) (x : U32) (i ei2 : U64) :
    Client B M V D W S OFFERS OUT :=
  { c with
    xid := x, last_xid := some x, entropy_index := ei2, tries := i,
    request_at := retryOrigin c x, known_tried := true }

/-- A retransmission's origin is not after the clock. -/
theorem retryOrigin_le (c : Client B M V D W S OFFERS OUT) (x : U32)
    (h : c.request_at.val ≤ c.now.val) : (retryOrigin c x).val ≤ c.now.val := by
  unfold retryOrigin
  split
  all_goals first
    | exact h
    | (split
       · exact h
       · exact le_refl _)

theorem retransmission_xid_inv (entropy : E) (c : Client B M V D W S OFFERS OUT) (x : U32)
    (h : Client.retransmission_xid asRef cl inst EInst c entropy = ok x) :
    RetryPick EInst entropy c x := by
  unfold Client.retransmission_xid at h
  unfold RetryPick
  cases hp : c.config.retransmission_identifiers <;> simp only [hp] at h
  case Reuse => exact (ok_inj h).symm
  case Random => exact h
  case Sequential => exact (ok_inj h).symm

theorem renewal_origin_eq (c : Client B M V D W S OFFERS OUT) (old : U32) :
    Client.renewal_origin asRef cl inst c old =
      ok (if c.xid = old then c.request_at else c.now) := by
  unfold Client.renewal_origin
  by_cases h : c.xid = old <;> simp [h]

/-- `Client.retry` up to its send, read back from its answer. -/
theorem retry_inv (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT)
    (he : c.entropy_index.val < 2 ^ 63) (ht : c.tries.val < 2 ^ 63)
    (h : Client.retry asRef cl inst EInst c entropy = ok c₁) :
    ∃ x i ei2, RetryPick EInst entropy c x ∧ i.val = c.tries.val + 1 ∧
      ei2.val = c.entropy_index.val + retryDraws c ∧
      Client.retry_send asRef cl inst EInst
        (retryClient c x i ei2) entropy c.xid = ok c₁ := by
  unfold Client.retry at h
  obtain ⟨x, hx, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨used, hu, h⟩ := bind_eq_ok _ _ _ h
  have hd : used.val = retryDraws c := by
    rw [DhcpEngineSend.retransmission_draws_spec] at hu
    unfold retryDraws
    cases hp : c.config.retransmission_identifiers <;> simp only [hp] at hu <;>
      rw [← ok_inj hu] <;> rfl
  have hb1 : c.tries.val + (1#u64).val ≤ U64.max := by scalar_tac
  obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (U64.add_spec (x := c.tries) (y := 1#u64) hb1)
  rw [hi, bind_ok] at h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok _ _ _ h
  have hb2 : c.entropy_index.val + used.val ≤ U64.max := by
    rw [hd]; unfold retryDraws; split <;> scalar_tac
  obtain ⟨ei2, hei2, hei2v⟩ := Library.ok_of_spec (U64.add_spec (x := c.entropy_index) (y := used) hb2)
  rw [hei2, bind_ok] at h
  have horig : i1 = retryOrigin c x := by
    unfold Client.retry_request_at at hi1
    unfold retryOrigin
    cases hp : c.phase <;> simp only [hp] at hi1 <;>
      first
      | exact (ok_inj hi1).symm
      | (rw [renewal_origin_eq] at hi1
         have := (ok_inj hi1).symm
         simp only at this
         by_cases hxe : x = c.xid <;> simp [hxe] at this ⊢ <;> exact this)
  subst horig
  refine ⟨x, i, ei2, ⟨retransmission_xid_inv asRef cl inst EInst entropy c x hx, ?_, ?_, h⟩⟩
  · have : (1#u64).val = 1 := rfl
    omega
  · rw [hei2v, hd]

/-- Decomposition of `Client.retry_send`: optional `prepare_discover` in
`Selecting`, followed by `Client.resend` and its scheduling branch. -/
structure RetrySendSplit (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (old : U32) where
  prepared : Client B M V D W S OFFERS OUT
  resend : Resend
  non_selecting : c.phase ≠ .Selecting → prepared = c
  selecting_prep : c.phase = .Selecting → Client.prepare_discover asRef cl inst c old = ok prepared
  resend_ok : Client.resend asRef cl inst prepared = ok resend
  backoff_branch : ∀ kind, resend = .Backoff kind → ∃ c₄,
    Client.emit asRef cl inst prepared kind = ok c₄ ∧
    Client.schedule_retry asRef cl inst EInst c₄ entropy = ok c₁
  renewal_branch : ∀ kind t, resend = .Renewal kind t → ∃ c₄,
    Client.emit asRef cl inst prepared kind = ok c₄ ∧
    Client.schedule_renewal asRef cl inst c₄ t = ok c₁
  nothing_branch : resend = .Nothing → c₁ = { prepared with next_at := none }

/-- What `Client.retry_send` does: SELECTING first runs
`Client.prepare_discover`, then the phase's resend. -/
theorem retry_send_split (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (old : U32)
    (h : Client.retry_send asRef cl inst EInst c entropy old = ok c₁) :
    Nonempty (RetrySendSplit asRef cl inst EInst entropy c c₁ old) := by
  unfold Client.retry_send at h
  obtain ⟨c₃, h3, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨r, hr, h⟩ := bind_eq_ok _ _ _ h
  have hpre : (c.phase ≠ .Selecting → c₃ = c) ∧
      (c.phase = .Selecting → Client.prepare_discover asRef cl inst c old = ok c₃) := by
    cases hp : c.phase <;> simp only [hp] at h3
    case Selecting => exact ⟨fun h' => absurd rfl h', fun _ => h3⟩
    all_goals exact ⟨fun _ => (ok_inj h3).symm, fun h' => by cases h'⟩
  exact ⟨{
    prepared := c₃
    resend := r
    non_selecting := hpre.1
    selecting_prep := hpre.2
    resend_ok := hr
    backoff_branch := fun kind hk => by subst hk; exact bind_eq_ok _ _ _ h
    renewal_branch := fun kind t hk => by subst hk; exact bind_eq_ok _ _ _ h
    nothing_branch := fun hk => by subst hk; exact (ok_inj h).symm
  }⟩

/-- `Client.prepare_discover` read back from its answer. -/
theorem prepare_discover_inv (c c' : Client B M V D W S OFFERS OUT) (old : U32)
    (h : Client.prepare_discover asRef cl inst c old = ok c') :
    (c.xid = old → c' = { c with discover_destination := BROADCAST }) ∧
    (c.xid ≠ old → ∃ secs a, Client.elapsed asRef cl inst c = ok secs ∧
      c' = { c with
        discover_secs := secs, offer_count := 0#usize, offers := a, choose_at := none,
        discover_destination := BROADCAST }) := by
  unfold Client.prepare_discover at h
  by_cases hx : c.xid = old
  · refine ⟨fun _ => ?_, fun h' => absurd hx h'⟩
    have hb : (c.xid != old) = false := by simp [hx]
    rw [hb] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact (ok_inj h).symm
  · refine ⟨fun h' => absurd h' hx, fun _ => ?_⟩
    have hb : (c.xid != old) = true := by simpa using hx
    rw [hb, ite_eq_left_of_eq_true _ _ (eq_self true)] at h
    obtain ⟨secs, hs, h⟩ := bind_eq_ok _ _ _ h
    obtain ⟨c'', hc, h⟩ := bind_eq_ok _ _ _ h
    obtain ⟨a, ha⟩ := DhcpEngineClient.clear_offers_spec asRef cl inst { c with discover_secs := secs }
    rw [ha] at hc
    obtain rfl := ok_inj hc
    exact ⟨secs, a, hs, (ok_inj h).symm⟩

/-- `Client.elapsed` reads only the clock and the start of the exchange. -/
theorem elapsed_congr (c c' : Client B M V D W S OFFERS OUT) (hn : c'.now = c.now)
    (hs : c'.started_at = c.started_at) :
    Client.elapsed asRef cl inst c' = Client.elapsed asRef cl inst c := by
  unfold Client.elapsed
  rw [hn, hs]

/-- `Client.schedule_retry` read back from its answer: the next moment is
the backoff's center for the try, less one second, plus the draw at the
entropy index (RFC 2131 §4.1). -/
theorem schedule_retry_inv (entropy : E) (c c' : Client B M V D W S OFFERS OUT)
    (hn : c.now.val ≤ 2 ^ 62) (he : c.entropy_index.val < 2 ^ 63)
    (h : Client.schedule_retry asRef cl inst EInst c entropy = ok c') :
    ∃ t ei' x, c' = { c with next_at := some t, entropy_index := ei' } ∧
      ei'.val = c.entropy_index.val + 1 ∧
      EInst.bounded entropy c.entropy_index 2000#u64 = ok x ∧
      t.val = c.now.val + retryCenter (c.tries.val - 1) - 1000 + min x.val 2000 := by
  unfold Client.schedule_retry at h
  obtain ⟨attempt, ha, h⟩ := bind_eq_ok _ _ _ h
  have hav : attempt.val = c.tries.val - 1 := by
    split at ha
    · rename_i h0
      obtain rfl := ok_inj ha
      rw [h0]; rfl
    · rename_i h0
      have h0' : c.tries.val ≠ 0 := fun h' => h0 (UScalar.eq_of_val_eq (by rw [h']; rfl))
      obtain ⟨d, hd, hdv⟩ := Library.ok_of_spec (U64.sub_spec (x := c.tries) (y := 1#u64)
        (by have : (1#u64).val = 1 := rfl; omega))
      rw [hd] at ha
      obtain rfl := ok_inj ha
      rw [hdv.1]; rfl
  obtain ⟨j, hj, h⟩ := bind_eq_ok _ _ _ h
  unfold draw at hj
  obtain ⟨x, hx, hj⟩ := bind_eq_ok _ _ _ hj
  have hjv : j.val = min x.val 2000 := by
    have h2000 : (2000#u64).val = 2000 := rfl
    split at hj
    · rename_i hgt
      obtain rfl := ok_inj hj
      have : 2000 < x.val := by simpa [gt_iff_lt, UScalar.lt_equiv, h2000] using hgt
      rw [h2000]; omega
    · rename_i hgt
      obtain rfl := ok_inj hj
      have : ¬ 2000 < x.val := by simpa [gt_iff_lt, UScalar.lt_equiv, h2000] using hgt
      omega
  obtain ⟨i, hi, hiv, ⟨hi4, hi64⟩⟩ := DhcpEngineSend.retry_center_spec attempt
  rw [hi, bind_ok] at h
  obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (U64.add_spec (x := c.now) (y := i) (by scalar_tac))
  rw [hi1, bind_ok] at h
  obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (U64.sub_spec (x := i1) (y := 1000#u64)
    (by have : (1000#u64).val = 1000 := rfl; omega))
  rw [hi2, bind_ok] at h
  obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (U64.add_spec (x := i2) (y := j)
    (by have : (1000#u64).val = 1000 := rfl; scalar_tac))
  rw [hi3, bind_ok] at h
  obtain ⟨i4, hi4', hi4v⟩ := Library.ok_of_spec (U64.add_spec (x := c.entropy_index) (y := 1#u64)
    (by scalar_tac))
  rw [hi4', bind_ok] at h
  refine ⟨i3, i4, x, ⟨(ok_inj h).symm, by rw [hi4v]; rfl, hx, ?_⟩⟩
  have h1000 : (1000#u64).val = 1000 := rfl
  rw [hi3v, hi2v.1, hi1v, hjv, hiv, hav, h1000]
  unfold retryCenter
  omega

end RetryCode

end DhcpClientStageRenew
