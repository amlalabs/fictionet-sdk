import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::take_reply`

The reply step: the reply `msg` on `route`, matched to the lookup at list
position `pos`. A position past the list or a slot out of range ends with
nothing done. Otherwise the step reads the reply's server (`route_server`)
and what the header decides (`classify_header`): a truncated reply on TCP
ends the lookup (`finish` with `Truncated`); one on UDP goes to TCP
(`again_over_tcp`); a failed extension asks again without OPT
(`again_classic`); a server fault removes the server (`server_fault`), and
the lookup asks again when it is still listed; NOERROR and NXDOMAIN record
the RTT sample (`record_rtt`) and give the answer section to the caller.
`take_reply_effect` states a run as `TakeReplyRun`, one constructor per
outcome, with the shared reads in `TakeReplyPick`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Reply

variable {B : Type} {L S A C Q P X R : Usize}

/-- The reads every run that reaches the header makes: the position is
listed, its slot is in range, the reply's server, the lookup's row, and what
the header decides. -/
structure TakeReplyPick (octInst : message.Octets B) (s : Dns L S A C Q P X) (pos : Usize)
    (route : Route) (msg : message.Message B R) (slot server : Usize) (row : Pending S A)
    (act : reply.HeaderAction) : Prop where
  listed : pos < s.lookups.count
  slot_eq : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups pos = ok slot
  inL : slot < L
  server_eq : reply.Dns.route_server s slot route = ok server
  read : Array.index_usize s.lookups.rows slot = ok row
  header : reply.classify_header octInst row route msg = ok act

/-- What a run of `take_reply` did. -/
inductive TakeReplyRun (octInst : message.Octets B) (s : Dns L S A C Q P X) (pos : Usize)
    (route : Route) (msg : message.Message B R) : reply.Taken → Dns L S A C Q P X → Prop
  | unlisted (big : s.lookups.count ≤ pos) :
      TakeReplyRun octInst s pos route msg .Ended s
  | unslotted {slot : Usize} (listed : pos < s.lookups.count)
      (slot_eq : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups pos = ok slot)
      (big : L ≤ slot) :
      TakeReplyRun octInst s pos route msg .Ended s
  | truncated {slot server : Usize} {row : Pending S A} {s' : Dns L S A C Q P X}
      (pick : TakeReplyPick octInst s pos route msg slot server row .Truncated)
      (finish : tick.Dns.finish s pos Failure.Truncated = ok s') :
      TakeReplyRun octInst s pos route msg .Ended s'
  | over_tcp {slot server : Usize} {row : Pending S A} {t : reply.Taken}
      {s' : Dns L S A C Q P X}
      (pick : TakeReplyPick octInst s pos route msg slot server row .Tcp)
      (again : reply.Dns.again_over_tcp s pos slot server = ok (t, s')) :
      TakeReplyRun octInst s pos route msg t s'
  | classic {slot server : Usize} {row : Pending S A} {t : reply.Taken}
      {s' : Dns L S A C Q P X}
      (pick : TakeReplyPick octInst s pos route msg slot server row .EdnsFailure)
      (again : reply.Dns.again_classic s pos slot server = ok (t, s')) :
      TakeReplyRun octInst s pos route msg t s'
  | fault_kept {slot server : Usize} {row : Pending S A} {id : U16} {s' : Dns L S A C Q P X}
      (pick : TakeReplyPick octInst s pos route msg slot server row .ServerFault)
      (readId : message.Message.id octInst msg = ok id)
      (fault : retry.Dns.server_fault s pos slot server route id = ok s')
      (kept : s'.lookups.count = s.lookups.count) :
      TakeReplyRun octInst s pos route msg .Again s'
  | fault_ended {slot server : Usize} {row : Pending S A} {id : U16} {s' : Dns L S A C Q P X}
      (pick : TakeReplyPick octInst s pos route msg slot server row .ServerFault)
      (readId : message.Message.id octInst msg = ok id)
      (fault : retry.Dns.server_fault s pos slot server route id = ok s')
      (gone : s'.lookups.count ≠ s.lookups.count) :
      TakeReplyRun octInst s pos route msg .Ended s'
  | answer {slot server : Usize} {row : Pending S A} {s' : Dns L S A C Q P X}
      (pick : TakeReplyPick octInst s pos route msg slot server row .Answer)
      (rtt : rtt.Dns.record_rtt s slot route = ok s') :
      TakeReplyRun octInst s pos route msg .Answer s'

/-- The run up to the header's decision. -/
private theorem take_reply_pick {octInst : message.Octets B} {s : Dns L S A C Q P X}
    {pos : Usize} {route : Route} {msg : message.Message B R} {slot server : Usize}
    {row : Pending S A} {act : reply.HeaderAction}
    (pick : TakeReplyPick octInst s pos route msg slot server row act) :
    reply.Dns.take_reply octInst s pos route msg =
      (match (generalizing := false) act with
      | reply.HeaderAction.Truncated => do
        let self1 ← tick.Dns.finish s pos Failure.Truncated
        ok (reply.Taken.Ended, self1)
      | reply.HeaderAction.Tcp => reply.Dns.again_over_tcp s pos slot server
      | reply.HeaderAction.EdnsFailure => reply.Dns.again_classic s pos slot server
      | reply.HeaderAction.ServerFault => do
        let i ← message.Message.id octInst msg
        let self1 ← retry.Dns.server_fault s pos slot server route i
        if self1.lookups.count = s.lookups.count then ok (reply.Taken.Again, self1)
        else ok (reply.Taken.Ended, self1)
      | reply.HeaderAction.Answer => do
        let self1 ← rtt.Dns.record_rtt s slot route
        ok (reply.Taken.Answer, self1)) := by
  have hb : ¬ s.lookups.count ≤ pos := by have := pick.listed; scalar_tac
  have hL : ¬ L ≤ slot := by have := pick.inL; scalar_tac
  unfold reply.Dns.take_reply
  simp only [ge_iff_le, hb, ↓reduceIte, pick.slot_eq, bind_ok, bind_tc_ok, hL, pick.server_eq,
    pick.read, pick.header]
  cases act <;> rfl

private theorem take_reply_of_run {octInst : message.Octets B} {s : Dns L S A C Q P X}
    {pos : Usize} {route : Route} {msg : message.Message B R} {t : reply.Taken}
    {s' : Dns L S A C Q P X} (run : TakeReplyRun octInst s pos route msg t s') :
    reply.Dns.take_reply octInst s pos route msg = ok (t, s') := by
  cases run with
  | unlisted big =>
    unfold reply.Dns.take_reply
    simp only [ge_iff_le, big, ↓reduceIte]
  | unslotted listed slot_eq big =>
    have hb : ¬ s.lookups.count ≤ pos := by scalar_tac
    unfold reply.Dns.take_reply
    simp only [ge_iff_le, hb, ↓reduceIte, slot_eq, bind_ok, bind_tc_ok, big]
  | truncated pick finish =>
    rw [take_reply_pick pick]
    simp only [finish, bind_ok, bind_tc_ok]
  | over_tcp pick again => rw [take_reply_pick pick]; exact again
  | classic pick again => rw [take_reply_pick pick]; exact again
  | fault_kept pick readId fault kept =>
    rw [take_reply_pick pick]
    simp only [readId, fault, kept, bind_ok, bind_tc_ok, ↓reduceIte]
  | fault_ended pick readId fault gone =>
    rw [take_reply_pick pick]
    simp only [readId, fault, gone, bind_ok, bind_tc_ok, ↓reduceIte]
  | answer pick rtt =>
    rw [take_reply_pick pick]
    simp only [rtt, bind_ok, bind_tc_ok]

private theorem run_of_take_reply {octInst : message.Octets B} {s : Dns L S A C Q P X}
    {pos : Usize} {route : Route} {msg : message.Message B R} {t : reply.Taken}
    {s' : Dns L S A C Q P X} (h : reply.Dns.take_reply octInst s pos route msg = ok (t, s')) :
    TakeReplyRun octInst s pos route msg t s' := by
  by_cases big : s.lookups.count ≤ pos
  · unfold reply.Dns.take_reply at h
    simp only [ge_iff_le, big, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .unlisted big
  have listed : pos < s.lookups.count := by scalar_tac
  have h0 := h
  unfold reply.Dns.take_reply at h
  simp only [ge_iff_le, big, ↓reduceIte] at h
  obtain ⟨slot, slot_eq, h⟩ := bind_ok_inv h
  by_cases bigL : L ≤ slot
  · simp only [ge_iff_le, bigL, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .unslotted listed slot_eq bigL
  have inL : slot < L := by scalar_tac
  simp only [ge_iff_le, bigL, ↓reduceIte] at h
  obtain ⟨server, server_eq, h⟩ := bind_ok_inv h
  obtain ⟨row, read, h⟩ := bind_ok_inv h
  obtain ⟨act, header, -⟩ := bind_ok_inv h
  have pick : TakeReplyPick octInst s pos route msg slot server row act :=
    { listed, slot_eq, inL, server_eq, read, header }
  rw [take_reply_pick pick] at h0
  cases act with
  | Truncated =>
    obtain ⟨s1, finish, h0⟩ := bind_ok_inv h0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h0)
    exact .truncated pick finish
  | Tcp => exact .over_tcp pick h0
  | EdnsFailure => exact .classic pick h0
  | ServerFault =>
    obtain ⟨id, readId, h0⟩ := bind_ok_inv h0
    obtain ⟨s1, fault, h0⟩ := bind_ok_inv h0
    by_cases kept : s1.lookups.count = s.lookups.count
    · simp only [kept, ↓reduceIte] at h0
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h0)
      exact .fault_kept pick readId fault kept
    · simp only [kept, ↓reduceIte] at h0
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h0)
      exact .fault_ended pick readId fault kept
  | Answer =>
    obtain ⟨s1, rtt, h0⟩ := bind_ok_inv h0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h0)
    exact .answer pick rtt

/-- The effect lemma of `Dns::take_reply`. -/
theorem take_reply_effect (octInst : message.Octets B) (s : Dns L S A C Q P X) (pos : Usize)
    (route : Route) (msg : message.Message B R) (t : reply.Taken) (s' : Dns L S A C Q P X) :
    reply.Dns.take_reply octInst s pos route msg = ok (t, s') ↔
      TakeReplyRun octInst s pos route msg t s' :=
  ⟨run_of_take_reply, take_reply_of_run⟩

end DnsEffect.Reply

namespace DnsEffect.Reply

variable {B : Type} {L S A C Q P X R : Usize}

/-- The dispatch of `take_reply` on the header's decision, once the reads
every run makes (`TakeReplyPick`) are known. -/
theorem take_reply_dispatch {octInst : message.Octets B} {s : Dns L S A C Q P X}
    {pos : Usize} {route : Route} {msg : message.Message B R} {slot server : Usize}
    {row : Pending S A} {act : reply.HeaderAction}
    (pick : TakeReplyPick octInst s pos route msg slot server row act) :
    reply.Dns.take_reply octInst s pos route msg =
      (match (generalizing := false) act with
      | reply.HeaderAction.Truncated => do
        let self1 ← tick.Dns.finish s pos Failure.Truncated
        ok (reply.Taken.Ended, self1)
      | reply.HeaderAction.Tcp => reply.Dns.again_over_tcp s pos slot server
      | reply.HeaderAction.EdnsFailure => reply.Dns.again_classic s pos slot server
      | reply.HeaderAction.ServerFault => do
        let i ← message.Message.id octInst msg
        let self1 ← retry.Dns.server_fault s pos slot server route i
        if self1.lookups.count = s.lookups.count then ok (reply.Taken.Again, self1)
        else ok (reply.Taken.Ended, self1)
      | reply.HeaderAction.Answer => do
        let self1 ← rtt.Dns.record_rtt s slot route
        ok (reply.Taken.Answer, self1)) :=
  take_reply_pick pick

end DnsEffect.Reply
