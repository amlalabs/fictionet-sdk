import DhcpEngine.Effect.Client.Elapsed
import DhcpEngine.Effect.Client.RetryRequestAt
import DhcpEngine.Effect.Client.RenewalOrigin
import DhcpEngine.Effect.Client.RetransmissionXid
import DhcpEngine.Effect.Client.PrepareDiscover
import DhcpEngine.Effect.Client.RetrySend
import DhcpEngine.Effect.Client.Retry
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
  unfold RetryPick
  cases (DhcpEffect.retransmission_xid_effect asRef cl inst EInst c entropy x).mp h with
  | reuse hp => rw [hp]
  | random hp hw => rw [hp]; exact hw
  | sequential hp => rw [hp]; try rfl

theorem renewal_origin_eq (c : Client B M V D W S OFFERS OUT) (old : U32) :
    Client.renewal_origin asRef cl inst c old =
      ok (if c.xid = old then c.request_at else c.now) :=
  DhcpEffect.renewal_origin_eq asRef cl inst c old

/-- `Client.retry` up to its send, read back from its answer. -/
theorem retry_inv (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT)
    (_he : c.entropy_index.val < 2 ^ 63) (_ht : c.tries.val < 2 ^ 63)
    (h : Client.retry asRef cl inst EInst c entropy = ok c₁) :
    ∃ x i ei2, RetryPick EInst entropy c x ∧ i.val = c.tries.val + 1 ∧
      ei2.val = c.entropy_index.val + retryDraws c ∧
      Client.retry_send asRef cl inst EInst
        (retryClient c x i ei2) entropy c.xid = ok c₁ := by
  cases (DhcpEffect.retry_effect asRef cl inst EInst c entropy c₁).mp h with
  | @run x used i i1 ei2 _ hx hu hiv hi1 hei2v h =>
  have hd : used.val = retryDraws c := by
    rw [DhcpEngineSend.retransmission_draws_spec] at hu
    unfold retryDraws
    cases hp : c.config.retransmission_identifiers <;> simp only [hp] at hu <;>
      rw [← ok_inj hu] <;> rfl
  have horig : i1 = retryOrigin c x := by
    rw [DhcpEffect.retry_request_at_eq] at hi1
    unfold retryOrigin
    cases hp : c.phase <;>
      simp only [hp, DhcpEffect.retryRenews, ↓reduceIte, Bool.false_eq_true] at hi1 <;>
      first
      | exact (ok_inj hi1).symm
      | (rw [renewal_origin_eq] at hi1
         have := (ok_inj hi1).symm
         simp only at this
         by_cases hxe : x = c.xid <;> simp [hxe] at this ⊢ <;> exact this)
  subst horig
  refine ⟨x, i, ei2, ⟨retransmission_xid_inv asRef cl inst EInst entropy c x hx, ?_, ?_, h⟩⟩
  · exact hiv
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
  have prep : ∀ {c₃ : Client B M V D W S OFFERS OUT},
      DhcpEffect.RetryPrepared asRef cl inst c old c₃ →
      (c.phase ≠ .Selecting → c₃ = c) ∧
        (c.phase = .Selecting → Client.prepare_discover asRef cl inst c old = ok c₃) := by
    intro c₃ p
    cases p with
    | selecting hp hpd => exact ⟨fun h' => absurd hp h', fun _ => hpd⟩
    | other hne => exact ⟨fun _ => rfl, fun h' => absurd h' hne⟩
  cases (DhcpEffect.retry_send_effect asRef cl inst EInst c entropy old c₁).mp h with
  | backoff p hr he hs =>
    exact ⟨{
      prepared := _, resend := _, non_selecting := (prep p).1, selecting_prep := (prep p).2
      resend_ok := hr
      backoff_branch := fun kind hk => by cases hk; exact ⟨_, he, hs⟩
      renewal_branch := fun kind t hk => by cases hk
      nothing_branch := fun hk => by cases hk
    }⟩
  | renewal p hr he hs =>
    exact ⟨{
      prepared := _, resend := _, non_selecting := (prep p).1, selecting_prep := (prep p).2
      resend_ok := hr
      backoff_branch := fun kind hk => by cases hk
      renewal_branch := fun kind t hk => by cases hk; exact ⟨_, he, hs⟩
      nothing_branch := fun hk => by cases hk
    }⟩
  | nothing p hr =>
    exact ⟨{
      prepared := _, resend := _, non_selecting := (prep p).1, selecting_prep := (prep p).2
      resend_ok := hr
      backoff_branch := fun kind hk => by cases hk
      renewal_branch := fun kind t hk => by cases hk
      nothing_branch := fun _ => rfl
    }⟩

/-- `Client.prepare_discover` read back from its answer. -/
theorem prepare_discover_inv (c c' : Client B M V D W S OFFERS OUT) (old : U32)
    (h : Client.prepare_discover asRef cl inst c old = ok c') :
    (c.xid = old → c' = { c with discover_destination := BROADCAST }) ∧
    (c.xid ≠ old → ∃ secs a, Client.elapsed asRef cl inst c = ok secs ∧
      c' = { c with
        discover_secs := secs, offer_count := 0#usize, offers := a, choose_at := none,
        discover_destination := BROADCAST }) := by
  cases (DhcpEffect.prepare_discover_effect asRef cl inst c old c').mp h with
  | same hx => exact ⟨fun _ => rfl, fun h' => absurd hx h'⟩
  | @fresh secs c'' hx hs hc =>
    refine ⟨fun h' => absurd h' hx, fun _ => ?_⟩
    obtain ⟨a, ha⟩ := DhcpEngineClient.clear_offers_spec asRef cl inst { c with discover_secs := secs }
    cases DhcpEffect.ok_inj (ha.symm.trans hc)
    exact ⟨secs, a, hs, rfl⟩

/-- `Client.elapsed` reads only the clock and the start of the exchange. -/
theorem elapsed_congr (c c' : Client B M V D W S OFFERS OUT) (hn : c'.now = c.now)
    (hs : c'.started_at = c.started_at) :
    Client.elapsed asRef cl inst c' = Client.elapsed asRef cl inst c :=
  DhcpEffect.elapsed_congr asRef cl inst c c' hn hs

/-- `Client.schedule_retry` read back from its answer: the next moment is
the backoff's center for the try, less one second, plus the draw at the
entropy index (RFC 2131 §4.1). -/
theorem schedule_retry_inv (entropy : E) (c c' : Client B M V D W S OFFERS OUT)
    (_hn : c.now.val ≤ 2 ^ 62) (_he : c.entropy_index.val < 2 ^ 63)
    (h : Client.schedule_retry asRef cl inst EInst c entropy = ok c') :
    ∃ t ei' x, c' = { c with next_at := some t, entropy_index := ei' } ∧
      ei'.val = c.entropy_index.val + 1 ∧
      EInst.bounded entropy c.entropy_index 2000#u64 = ok x ∧
      t.val = c.now.val + retryCenter (c.tries.val - 1) - 1000 + min x.val 2000 := by
  exact DhcpEffect.schedule_retry_reads asRef cl inst EInst h

end RetryCode

end DhcpClientStageRenew
