import DhcpEngine.Lemmas.Client.Stage.Retry.Code

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientStageRenew

open DhcpClientView

section RetryStart

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- `Client.output_room` answering true: room for six more outputs. -/
theorem output_room_inv (c : Client B M V D W S OFFERS OUT) (xs : List (Output B))
    (hq : QueueProofs.Holds c.outputs xs) (h : Client.output_room asRef cl inst c = ok true) :
    xs.length + 6 ≤ OUT.val := by
  unfold Client.output_room at h
  split at h
  · rename_i hge
    have hge' : 6 ≤ OUT.val := by
      have : (6#usize).val = 6 := rfl
      have := (UScalar.le_equiv _ _).1 hge
      omega
    obtain ⟨n, hn, hnv⟩ := QueueProofs.len_spec c.outputs xs hq
    rw [hn, bind_ok] at h
    obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec (Usize.sub_spec (x := OUT) (y := 6#usize)
      (by have : (6#usize).val = 6 := rfl; omega))
    rw [hr, bind_ok] at h
    have hle : n ≤ r := of_decide_eq_true (ok_inj h)
    have hle' := (UScalar.le_equiv _ _).1 hle
    have : (6#usize).val = 6 := rfl
    omega
  · simp at h

/-- The 'xid' of a retransmission meets `Dhcp.XidMust`: the outstanding one,
the entropy word, or the next sequential one after the outstanding one, the
last the client picked. -/
theorem xidMust_of_retry (entropy : E) (c : Client B M V D W S OFFERS OUT) (x : U32)
    (hx : RetryPick EInst entropy c x) (hlast : c.last_xid = some c.xid)
    (r : Dhcp.ClientRunStep) (hre : r.e.isRetransmit = true) (hstart : r.e.isStart = false)
    (hs : r.s.xid = ofU32 c.xid)
    (hout : ∀ y ∈ r.out, y.1.picksXid = true → y.2.1.xid = ofU32 x) :
    Dhcp.XidMust id (wordAt EInst entropy c.entropy_index) (c.last_xid.map ofU32) r := by
  intro y hy hpick
  rw [hout y hy hpick]
  unfold RetryPick at hx
  split at hx
  · right; right
    exact ⟨hre, by rw [hs, hx]⟩
  · left
    unfold wordAt
    rw [hx, Result.match.ok]
    rfl
  · right; left
    refine ⟨hstart, ofU32 c.xid, by rw [hlast]; rfl, ?_⟩
    rw [hx]
    exact DhcpEngineSend.u32Of_wrapping_add_one c.xid

theorem resend_renewing (c : Client B M V D W S OFFERS OUT) (l : Lease B)
    (hp : c.phase = .Renewing) (hl : c.lease = some l) :
    Client.resend asRef cl inst c = ok (.Renewal (.Renew l.configuration.address l.server) l.t2) := by
  unfold Client.resend
  rw [hp, hl]

theorem resend_rebinding (c : Client B M V D W S OFFERS OUT) (l : Lease B)
    (hp : c.phase = .Rebinding) (hl : c.lease = some l) :
    Client.resend asRef cl inst c = ok (.Renewal (.Rebind l.configuration.address) l.expires) := by
  unfold Client.resend
  rw [hp, hl]

/-- What a due retransmission's round starts from: the timer's facts, the
room `Client.fire_ordinary` checked, and `Client.retry` up to its send. -/
structure RetryStart (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (x : U32) (i ei2 : U64) :
    Prop where
  cand : c.candidate = none
  next : reachedB c.now c.next_at = true
  lease : ∀ l, c.lease = some l → reachedB c.now l.expires = false ∧
    (c.phase = .Renewing → reachedB c.now l.t2 = false)
  phase : c.phase = .Selecting ∨ c.phase = .Requesting ∨ c.phase = .Rebooting ∨
    c.phase = .Renewing ∨ c.phase = .Rebinding ∨ c.phase = .Informing
  room : (itemsOf c.outputs).length + 6 ≤ OUT.val
  pick : RetryPick EInst entropy c x
  tries : i.val = c.tries.val + 1
  draws : ei2.val = c.entropy_index.val + retryDraws c
  send : Client.retry_send asRef cl inst EInst
    (retryClient c x i ei2) entropy c.xid = ok c₁

theorem retry_start (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c c₁ : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (hinv : Inv asRef inst EInst config vals entropy c g T) (hfresh : Fresh c)
    (ht : Client.timer asRef cl inst c = ok (some .Retry))
    (hf : Client.fire asRef cl inst EInst c entropy = ok (true, c₁)) :
    ∃ x i ei2, RetryStart asRef cl inst EInst entropy c c₁ x i ei2 := by
  obtain ⟨hcand, hnext, hlease, hph⟩ := timer_retry_inv asRef cl inst c ht
  obtain ⟨hroom, hretry⟩ := fire_retry asRef cl inst EInst entropy c c₁ ht hf
  have he : c.entropy_index.val < 2 ^ 63 := by have := hfresh.2.1; omega
  have htr : c.tries.val < 2 ^ 63 := by have := hfresh.2.2; omega
  obtain ⟨x, i, ei2, ⟨hx, hi, hei, hs⟩⟩ := retry_inv asRef cl inst EInst entropy c c₁ he htr hretry
  exact ⟨x, i, ei2, {
    cand := hcand, next := hnext, lease := hlease, phase := hph,
    room := output_room_inv asRef cl inst c _ hinv.queue hroom,
    pick := hx, tries := hi, draws := hei, send := hs }⟩

end RetryStart

end DhcpClientStageRenew
