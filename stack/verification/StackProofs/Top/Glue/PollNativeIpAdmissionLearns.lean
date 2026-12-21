import StackProofs.Top.Glue.PollNativeIpAdmissionArrive4

/-! The IPv4 arrival that decodes a Redirect: the native run goes to `handle_redirect` with the
sender and the message of that very datagram, whole or completed by its last fragment. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {call : IpCallAt R MB} {host after : StackDifftest.StackHost R MB}
  {ip done : StackEffect.StackIp R MB}

/-- A fragment that completes a datagram: `v4::fragment` is `v4::reassembled` there. -/
theorem Completes4.run {middle : StackEffect.StackIp R MB} {now : U64} {link : fictionet_interface_packets.LinkCast}
    {packet : Slice U8} {slot : Usize} (completes : Completes4 ip middle now link packet slot) :
    v4.fragment (ipMem R MB) ip now link packet = v4.reassembled (ipMem R MB) middle middle.host.now slot := by
  obtain ⟨header, expired, opened, ended, marked, placed, kept, clock, start, stop, data, parsing, starting, slicing,
    ⟨eights, multiple, whole8⟩, room, stopping, choice, expiring, opening, some_, ending, marking, placing, keeping,
    completing, rfl⟩ := completes
  have len : (Slice.len data).val = data.length := rfl
  obtain ⟨left, rooming, value, _⟩ := ok_of_spec
    (UScalar.sub_spec (x := ip.reasm.data_max) (y := Slice.len data) (by omega))
  have small : ¬ Slice.len data > ip.reasm.data_max := fun h => by
    have : ip.reasm.data_max.val < (Slice.len data).val := h
    omega
  have inside : ¬ start > left := fun h => by
    have : left.val < start.val := h
    omega
  have even : ¬ (header.more_fragments && decide (¬ eights = true)) = true := by
    cases more : header.more_fragments
    · simp
    · simp [whole8 more]
  unfold v4.fragment
  rw [parsing, bind_ok]
  dsimp only
  simp only [lift, bind_ok]
  rw [starting, bind_ok, slicing, bind_ok, multiple, bind_ok]
  rw [ite_eq_right (by simpa using even), ite_eq_right small, rooming, bind_ok, ite_eq_right inside, choice, bind_ok,
    stopping, bind_ok]
  unfold key4 at expiring opening
  rw [expiring, bind_ok, opening, bind_ok]
  simp only [Std.uncurry_apply_pair]
  rw [ite_eq_right some_, ending, bind_ok]
  simp only [Std.uncurry_apply_pair, ↓reduceIte]
  rw [marking, bind_ok]
  simp only [Std.uncurry_apply_pair, ↓reduceIte]
  rw [placing, bind_ok]
  simp only [Std.uncurry_apply_pair, bind_ok, Bool.false_eq_true, ↓reduceIte]
  unfold keepHeaders4 at keeping
  by_cases zero : start = 0#usize
  swap
  · rw [ite_eq_right zero] at keeping ⊢
    cases Library.ok_inj keeping
    rw [completing, bind_ok, ite_eq_left rfl]
  rw [ite_eq_left zero] at keeping ⊢
  obtain ⟨slots, reading, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨old, indexing, keeping⟩ := Library.bind_ok_inv keeping
  replace reading : Array.Insts.CoreConvertAsRefSlice.as_ref placed.slots = ok slots := reading
  rw [reading, bind_ok, indexing, bind_ok]
  by_cases empty : old.head = 0#usize
  swap
  · rw [ite_eq_right empty] at keeping ⊢
    cases Library.ok_inj keeping
    rw [completing, bind_ok, ite_eq_left rfl]
  rw [ite_eq_left empty] at keeping ⊢
  obtain ⟨headers, cutting, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨held, holding, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨⟨places, back⟩, opened_, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨⟨gathering, put⟩, pointing, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨length, measuring, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨⟨quote, unquote⟩, quoting, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨octets, copying, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨copied, copied_, keeping⟩ := Library.bind_ok_inv keeping
  cases Library.ok_inj keeping
  replace opened_ : Array.Insts.CoreConvertAsMutSlice.as_mut held.slots = ok (places, back) := opened_
  rw [cutting, bind_ok, holding, bind_ok, opened_, bind_ok]
  simp only [Std.uncurry_apply_pair] at pointing ⊢
  rw [pointing, bind_ok]
  simp only [Std.uncurry_apply_pair]
  rw [measuring, bind_ok, quoting, bind_ok]
  simp only [Std.uncurry_apply_pair]
  rw [copying, bind_ok, copied_, bind_ok, completing, bind_ok, ite_eq_left rfl]

/-- The host at which the completed datagram is read, from the host the call found: a reassembly
whose time was over ended, and the clock is the fragment's. -/
theorem IpOwedKept.completes4 (cut : IpClocksCut call.clock) {now : U64}
    (enters : Entered4 call now ip) {middle : StackEffect.StackIp R MB}
    {link : fictionet_interface_packets.LinkCast} {packet : Slice U8} {slot : Usize} {said : _}
    (op : call.op = .arrive (.Packet (.Ipv4 packet link)) said)
    (completes : Completes4 ip middle now link packet slot) :
    IpOwedKept call ip.host middle.host := by
  refine .timed fun here => ?_
  have time : call.clock now := cut _ (.inl rfl) _ enters.1
  have same : ip.reasm = call.before.reasm := by obtain ⟨_, _, _, rfl⟩ := enters; rfl
  obtain ⟨header, expired, opened, ended, marked, placed, kept, clock, start, stop, data, parsing, starting, slicing,
    _, room, stopping, choice, expiring, opening, some_, ending, marking, placing, keeping, completing, rfl⟩ := completes
  have first : call.clock clock := by
    rcases branch_inv choice with ⟨_, same⟩ | ⟨_, same⟩ <;> rw [← Library.ok_inj same]
    · exact time
    · exact here
  have settles : call.op.Settles := .inl ⟨packet, link, said, op⟩
  exact (IpOwedKept.expire_key settles cut first (fun _ _ _ finds active over cutting keeps => by
    rw [same] at finds active over ⊢
    exact .arrived4 op parsing enters choice finds active over cutting keeps) expiring).trans
    (IpOwedQuiet.clock (call := call) settles expired.host first).kept

/-- `v4::arrive`, when the call decodes a Redirect. -/
theorem IpOwedKept.arrive4_redirect (cut : IpClocksCut call.clock) {now : U64}
    (enters : Entered4 call now ip) {sender : U32} {message : Slice U8}
    {link : fictionet_interface_packets.LinkCast} {packet : Slice U8} {said : _}
    (op : call.op = .arrive (.Packet (.Ipv4 packet link)) said) (of : Redirected call host sender message) {answer : _}
    (run : v4.arrive (ipMem R MB) ip now link packet = ok (answer, done)) :
    IpOwedKept call ip.host done.host [.redirect sender message] := by
  have time : call.clock now := cut _ (.inl rfl) _ enters.1
  have learns := of
  unfold v4.arrive at run
  cases of with
  | @whole _ _ _ _ _ cast _ _ _ same entered decoded addressed ours unbroken reads kind place =>
    cases op.symm.trans same
    obtain ⟨icmp, slicing, long, summing⟩ := reads
    obtain ⟨rfl, rfl⟩ := entered.one enters
    obtain ⟨_, _, settled, again, settles, clock, moved, ticked, moving⟩ := place
    obtain ⟨rfl, rfl⟩ := again.one enters
    rw [decoded, bind_ok] at run
    dsimp only at run
    rw [addressed, bind_ok] at run
    obtain ⟨no, noting, run⟩ := Library.bind_ok_inv run
    have ours_ : no = false := by
      cases cast <;> first | exact (Library.ok_inj noting).symm | exact (ours rfl).elim
    rw [ours_, ite_eq_right (by decide), unbroken, bind_ok,
      ite_eq_right (by decide)] at run
    obtain ⟨⟨_, other⟩, delivered, run⟩ := Library.bind_ok_inv run
    refine .lastIp run ?_
    change IpOwedKept call ip.host other _
    unfold v4.deliver at delivered
    rw [ite_eq_left icmp] at delivered
    unfold v4.icmp at delivered
    rw [decoded, bind_ok] at delivered
    dsimp only at delivered
    rw [slicing, bind_ok, summing, bind_ok] at delivered
    rw [ite_eq_right (by simp; scalar_tac), kind, bind_ok] at delivered
    obtain ⟨_, _, delivered⟩ := Library.bind_ok_inv delivered
    rw [ite_eq_right (by decide), ite_eq_left rfl] at delivered
    rcases settles with ⟨full, settling, freed⟩ | ⟨free, rfl⟩
    · rw [ite_eq_left full, settling, bind_ok, ite_eq_right freed, ticked, bind_ok] at delivered
      simp only [Std.uncurry_apply_pair] at delivered
      rw [moving, bind_ok] at delivered
      obtain ⟨_, learned, delivered⟩ := Library.bind_ok_inv delivered
      exact (IpOwedKept.settle (.arrive4 ⟨packet, link, said, op⟩ enters) cut time settling).trans
        ((IpOwedKept.moved cut time ticked moving).trans (.last delivered (.redirect learns learned)))
    · rw [ite_eq_right free, ticked, bind_ok] at delivered
      simp only [Std.uncurry_apply_pair] at delivered
      rw [moving, bind_ok] at delivered
      obtain ⟨_, learned, delivered⟩ := Library.bind_ok_inv delivered
      exact (IpOwedKept.moved cut time ticked moving).trans (.last delivered (.redirect learns learned))
  | @completed _ unit _ _ _ first header cast arrived _ middle slot found _ same opened reached here fragment entered
      completes joins kept untaken decoded addressed ours reads kind =>
    cases op.symm.trans same
    obtain ⟨icmp, slicing, long, summing⟩ := reads
    obtain ⟨rfl, rfl⟩ := entered.one enters
    rw [opened, bind_ok] at run
    dsimp only at run
    rw [reached, bind_ok] at run
    obtain ⟨no, noting, run⟩ := Library.bind_ok_inv run
    have ours_ : no = false := by
      cases arrived <;> first | exact (Library.ok_inj noting).symm | exact (here rfl).elim
    rw [ours_, ite_eq_right (by decide), fragment, bind_ok, ite_eq_left rfl,
      completes.run] at run
    obtain ⟨_, octets, back, octet, code, joined, finding, reading, indexing, coding, joining, packing⟩ := joins
    cases Library.ok_inj (kept.symm.trans finding)
    unfold v4.reassembled at run
    rw [finding, bind_ok, reading, bind_ok] at run
    simp only [Std.uncurry_apply_pair] at run
    rw [indexing, bind_ok, coding, bind_ok, joining, bind_ok] at run
    simp only [Std.uncurry_apply_pair, ↓reduceIte] at run
    rw [packing, bind_ok, untaken, bind_ok] at run
    rw [decoded, bind_ok] at run
    dsimp only at run
    obtain ⟨other, answered, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    refine .lastIp run ?_
    change IpOwedKept call ip.host other _
    rw [ite_eq_left icmp, addressed, bind_ok] at answered
    obtain ⟨no', noting, answered⟩ := Library.bind_ok_inv answered
    have mine_ : no' = false := by
      cases cast <;> first | exact (Library.ok_inj noting).symm | exact (ours rfl).elim
    rw [mine_, ite_eq_right (by decide), slicing, bind_ok,
      summing, bind_ok, ite_eq_left (by simp; scalar_tac), kind, bind_ok] at answered
    iterate 2 obtain ⟨_, _, answered⟩ := Library.bind_ok_inv answered
    rw [ite_eq_right (by simp), ite_eq_left rfl] at answered
    exact (IpOwedKept.completes4 cut enters op completes).trans (.redirect learns answered)

end StackGlue.Poll
