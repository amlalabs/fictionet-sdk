import IpLayer.Lemmas.DeferralKept
import IpLayer.Step.Prepare
import IpLayer.Top.Join.Retries
import IpLayer.Top.Rfc.NoticeAddress

/-! # A message IP owes, put off by the layer below

When the layer below cannot take the first message IP owes, IP keeps the message's next hop and when
to offer it again (`deferred_for`). `PutOff ip t hop`: at the time `t` IP still waits with a message
to `hop`. `wake_put_off`: IP owes a message and its wake is later than `t`, so it waits at `t` with
that message. Every other law says what one call may do to a wait: only `deferred_for` starts one,
for the message `prepare` offered, and `unblocked` ends it.

Setting IP's addresses is not here. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerMoves IpLayerExpire
open FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {t : U64} {hop : List UInt8}

/-- At `t` IP still waits to offer a message to `hop` again: until a later time, or until the layer
below makes progress. -/
def PutOff (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (t : U64) (hop : List UInt8) : Prop :=
  ∃ to_ retry, ip.retry = some (to_, retry) ∧ addrOf to_ = hop ∧ ∀ a, retry = .At a → t < a

/-- IP was told to wait, and not for which hop. No call of the stack leaves IP so. -/
def PutOffUnnamed (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  ip.retry = none ∧ ip.deferred_at ≠ core.num.U64.MAX

/-- IP owes a message and its wake is later than `t`: it waits at `t` with the first one it owes. -/
theorem wake_put_off {f : StackBoundary.Frame} {more : List StackBoundary.Frame} {wake : U64}
    (owes : IpLayerQueue.Owes mem ip.host.icmp (f :: more))
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem ip = ok wake)
    (later : t < wake) : PutOff ip t f.nextHop ∨ PutOffUnnamed ip := by
  obtain ⟨_, read, -, first⟩ := IpLayerQueue.front_spec mem ip.host.icmp _ owes
  obtain ⟨unit, rfl, -, -, named, -⟩ := first f more rfl
  have some_ : ip.host.icmp.len ≠ 0#usize := by
    intro none_
    have size := owes.frames_len
    simp [none_] at size
  have never (zero : (ok 0#u64 : Result U64) = ok wake) : False := by
    cases Library.ok_inj zero
    scalar_tac
  rw [IpEffect.ip_wake_exact, IpEffect.ipWake, ite_eq_right some_] at run
  cases waits : ip.retry with
  | none =>
    refine .inr ⟨waits, fun cleared => never ?_⟩
    simpa [waits, cleared] using run
  | some held =>
    obtain ⟨to_, retry⟩ := held
    simp only [waits, read, bind_ok, IpLayerDropTo.same_hop_spec, named, decide_eq_true_eq] at run
    split at run
    · next same =>
      refine .inl ⟨to_, retry, waits, same, ?_⟩
      rintro a rfl
      have value := IpEffect.wake_at_value mem ip _ _ run
      simp only [IpEffect.wakeRetryAt] at value
      scalar_tac
    · exact (never run).elim

/-- A call that keeps the deferral or clears it starts no wait. -/
theorem _root_.IpLayerMoves.DeferralKept.put_off (kept : DeferralKept ip ip') (put : PutOff ip' t hop) :
    PutOff ip t hop := by
  obtain ⟨to_, retry, waits, rest⟩ := put
  rcases kept with ⟨-, same⟩ | ⟨-, cleared⟩
  · exact ⟨to_, retry, same ▸ waits, rest⟩
  · simp [cleared] at waits

/-- A call that keeps the deferral or clears it leaves no wait without its hop. -/
theorem _root_.IpLayerMoves.DeferralKept.named (kept : DeferralKept ip ip') (named : ¬ PutOffUnnamed ip) :
    ¬ PutOffUnnamed ip' := by
  unfold DeferralKept at kept
  unfold PutOffUnnamed at *
  grind

/-! ### What each call may do to a wait -/

theorem prepare_deferral {H : Whole.Hosts} {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {l h o} (rel : IpRelHosts mem H c₀ e4 g4 g6 ct ip l h)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem ip now = ok (o, ip')) :
    DeferralKept ip ip' := by
  obtain ⟨_, _, _, _, at_⟩ := rel
  obtain ⟨_, _, _, _, post⟩ := ip_prepare_spec_at mem _ _ _ _ _ _ _ _ at_.inv at_.v6_entries
    (at_.inv.unfinished at_.runsInit) run
  exact post.deferral.imp_right fun ⟨mark, retry, _⟩ => ⟨mark, retry⟩

theorem arrive_deferral (laws : MemLaws mem) {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (run : (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
      mem).arrive ip now below = ok (a, ip')) : DeferralKept ip ip' :=
  (ip_arrive_moves laws run).1.moves.deferral

/-- `prepare` offered the first message and the layer below put it off: IP waits with that message,
to the time it was told, and with no other. -/
theorem deferred_for_put_off {H : Whole.Hosts} {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {l h unit offered retry} (rel : IpRelHosts mem H c₀ e4 g4 g6 ct ip l h)
    (prepared : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem ip now =
      ok (some unit, offered))
    (put : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for mem offered now
      retry = ok ip') :
    ¬ PutOffUnnamed ip' ∧ (PutOff ip' t hop →
      addrOf unit.requested.next_hop = hop ∧ ∀ a, retry = .At a → t < a) := by
  obtain ⟨_, _, _, _, at_⟩ := rel
  obtain ⟨q, _, _, _, post⟩ := ip_prepare_spec_at mem _ _ _ _ _ _ _ _ at_.inv at_.v6_entries
    (at_.inv.unfinished at_.runsInit) prepared
  obtain ⟨_, front, deferred, read, rfl⟩ := IpEffect.ip_deferred_for_effect put
  obtain ⟨_, same, -⟩ := IpEffect.ip_deferred_effect mem offered now
  cases Library.ok_inj (deferred.symm.trans same)
  obtain ⟨_, first, -, named⟩ := IpLayerQueue.front_spec mem offered.host.icmp _ post.inv.owed
  cases Library.ok_inj (read.symm.trans first)
  cases owed : q.owed with
  | nil => cases post.owed_nil_none owed
  | cons f more =>
    obtain ⟨_, rfl, -, -, hop, -⟩ := named f more owed
    obtain ⟨_, unit_, -, -, hop', -⟩ := post.front f more owed fun put => by cases post.deferred_none put
    cases unit_
    refine ⟨by simp [PutOffUnnamed], ?_⟩
    rintro ⟨_, _, waits, rfl, before⟩
    cases waits
    exact ⟨hop'.trans hop.symm, before⟩

/-- After `unblocked` IP waits with nothing. -/
theorem unblocked_not_put_off
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked mem ip = ok ip') :
    ¬ PutOff ip' t hop ∧ ¬ PutOffUnnamed ip' := by
  rw [IpEffect.ip_unblocked_effect] at run
  cases Library.ok_inj run
  simp [PutOff, PutOffUnnamed]

private theorem timed_put_off (kept : DeferralKept ip ip')
    (timed : ∀ hop, ip'.retry ≠ some (hop, .OnLowerProgress)) (put : PutOff ip' t hop) :
    PutOff ip t hop ∧ ∃ later, ¬ PutOff ip later hop := by
  refine ⟨kept.put_off put, ?_⟩
  obtain ⟨to_, until_ | _, waits, -⟩ := put
  · refine ⟨until_, fun ⟨_, _, held, _, before⟩ => lt_irrefl until_ (before until_ ?_)⟩
    rcases kept with ⟨-, same⟩ | ⟨-, cleared⟩
    · simp_all
    · simp [cleared] at waits
  · exact absurd waits (timed to_)

/-- After the layer below made progress IP waits only if it did before, and to a time. -/
theorem lower_progress_put_off
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem ip = ok ip')
    (put : PutOff ip' t hop) : PutOff ip t hop ∧ ∃ later, ¬ PutOff ip later hop :=
  timed_put_off (ip_lower_progress_moves (now := t) run).deferral (IpEffect.ip_lower_progress_timed run) put

/-- After a notice of the layer below IP waits only if it did before, and to a time. -/
theorem notice_put_off (laws : MemLaws mem) {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (notice : ∀ packet, below ≠ .Packet packet)
    (run : (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
      mem).arrive ip now below = ok (a, ip'))
    (put : PutOff ip' t hop) : PutOff ip t hop ∧ ∃ later, ¬ PutOff ip later hop := by
  obtain ⟨link, timed⟩ := ip_arrive_moves laws run
  refine timed_put_off link.moves.deferral ?_ put
  cases below with
  | Packet packet => exact absurd rfl (notice packet)
  | _ => exact timed

end IpLayerTop
