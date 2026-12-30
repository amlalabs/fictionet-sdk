import IpLayer.Lemmas.V6.Base.DecodeUpper
import IpLayer.Top.Inside.ErrorHeard
import IpLayer.Top.Inside.Owed
import IpLayer.Top.Inside.Written4
import IpLayer.Top.Inside.Written6
import IpLayer.Lemmas.Id4.HostIds
import IpLayer.Top.FramesOwed
import IpLayer.Top.LocalCall
import IpLayer.Top.MessageAt
import IpLayer.Top.OwedWithout

/-! # A message that the host owes itself leaves and arrives

`RoutedAt.owed_inside`: a message owed that is for the host itself leaves (`Host::emit_icmp_at`), and its octets arrive at once
(`Host::arrive_local`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerId4 IpLayerV4 IpLayerV6 IpLayerOwedSource Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} {now : U64}
  {host' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {m : OwedMessage} {older newer : List OwedMessage} {f : StackBoundary.Frame}
  {out p : Slice U8}

/-- The arrival of the octets of `f` at the host that sent them. -/
def cameBack (f : StackBoundary.Frame) : Whole.Below :=
  if (frameKey f).ipv6 then .input (.ipv6 f.bytes false) else .input (.ipv4 f.bytes .unicast)

/-- An ICMPv4 message that the host wrote arrives inside. -/
private theorem RoutedAt.arrive_icmp4 (at_ : RoutedAt mem c₀ h s st) (forward : s.host.now.val ≤ (callNow now).val)
    {d : Ipv4Datagram} (written : Written4 d (wire p.val)) (icmp : d.header.protocol.toNat = 1) (some_ : 0 < d.payload.length)
    (own : OwnMessage4 d.payload) (self : st.ToSelf c₀ (callNow now).val (destination4 (wire p.val))) :
    ∃ a host ev address, Host.arrive_local mem s.host now p = ok (a, host) ∧
      CameInside mem c₀ h s st (callNow now) (.input (.ipv4 (wire p.val) .unicast)) a host ev address ∧
      BringsError a := by
  obtain ⟨-, -, -, more, offset, payload⟩ := meaning4_reads written.encodes.fields.meaning
  have formed := (encodes4_source written.encodes).1
  have icmp : v4Protocol (wire p.val) = 1 := (meaning4_kind written.encodes.fields.meaning).1.symm.trans icmp
  rw [payload] at some_ own
  have plain : options4 (wire p.val) = [] := by simp [options4, header4, v4Ihl, written.first, optionList]
  obtain ⟨taken, run, read⟩ := ok_of_spec (taken_ingress_spec p)
  cases taken with
  | none => exact absurd ⟨formed, clean4_of_first written.first, by rw [plain]; rfl⟩ read
  | some =>
    obtain ⟨a, host, ev, address, run, came⟩ := at_.arrive_inside4 forward run
      ⟨more ▸ written.whole.2, offset ▸ written.whole.1⟩ self (absurd icmp ·) fun _ => ⟨some_, own.1, own.2.1⟩
    refine ⟨a, host, ev, address, run, came, came.brings_error (fun n d up => ?_)
      (fun _ _ is => by cases is; exact own) nofun⟩
    cases (came.handed up).1 with
    | four _ cut handed => exact handed.not_icmp (by rw [cut, (datagram4_header_eq _ formed).protocol, icmp])

/-- An ICMPv6 message right after its header that is no Echo Request arrives inside. -/
private theorem RoutedAt.arrive_icmp6 (at_ : RoutedAt mem c₀ h s st) (forward : s.host.now.val ≤ (callNow now).val)
    (own : Plain6 (wire p.val)) (icmp : v6NextHeader (wire p.val) = nhIcmpv6)
    (self : st.ToSelf c₀ (callNow now).val (destination6 (wire p.val))) :
    ∃ a host ev address, Host.arrive_local mem s.host now p = ok (a, host) ∧
      CameInside mem c₀ h s st (callNow now) (.input (.ipv6 (wire p.val) false)) a host ev address ∧
      BringsError a := by
  obtain ⟨whole, quiet⟩ := own.answer icmp
  obtain ⟨header, offset, decode, upper, there, short⟩ := decode6_upper (protocol := 58#u8) whole icmp (by decide)
  obtain ⟨a, host, ev, address, run, came, other⟩ :=
    at_.arrive_inside6 forward decode upper short self (fun _ => there ▸ quiet.1) (absurd rfl ·)
  exact ⟨a, host, ev, address, run, came, came.brings_error (other rfl) nofun fun _ _ is => by cases is; exact ⟨icmp, quiet.2⟩⟩

/-- A message for the host itself is a plain packet. -/
theorem RoutedAt.self_plain (at_ : RoutedAt mem c₀ h s st) {owed left : List StackBoundary.Frame}
    (without : OwedWithout f owed left)
    {t : Nat} (self : st.ToSelf c₀ t (frameKey f).destination) : Simple4 f.bytes ∨ ∃ n, Simple6 f.bytes n := by
  obtain ⟨_, m, _, rfl, -, sound, -⟩ := without
  obtain ⟨d, written, -⟩ | ⟨p, x, written, -⟩ := at_.self_message (sound m (by simp)).own self
  · obtain ⟨⟨long, -⟩, -⟩ := encodes4_source written.encodes
    have total := written.encodes.2.1
    refine .inl (simple4_of_encodes written.encodes ?_ written.whole.2 written.whole.1).1
    rw [(meaning4_reads written.encodes.fields.meaning).2.2.2.2.2]
    simp only [payload4, slice, v4Ihl, written.first, List.length_take, List.length_drop]
    omega
  · exact .inr ⟨_, simple6_of_encodes (written.encodes (protocolConfig6 h.host)) (by rw [written.next]; decide)⟩

private theorem RoutedAt.leaves_arrives (at_ : RoutedAt mem c₀ h s st) (forward : s.host.now.val ≤ (callNow now).val)
    (holds : Holds mem s.host.icmp (older ++ m :: newer)) (queue : st.q.owed = (older ++ m :: newer).flatMap OwedMessage.frames)
    (before : ∀ o ∈ older, o.gone = 0 → ¬ st.ToSelf c₀ (callNow now).val (frameKey o.toFrame).destination) (start : m.gone = 0)
    (leaves : LeavesQueue mem s.host now m (older ++ newer) host' out)
    (self : st.ToSelf c₀ (callNow now).val (frameKey m.toFrame).destination) :
    ∃ taken sent4 sent6,
      let st' := { st with q := { st.q with owed := (older ++ newer).flatMap OwedMessage.frames, sent4, sent6 } }
      let ev := .inHost (callNow now).val (.out (callNow now).val { m.toFrame with nextHop := (frameKey m.toFrame).destination })
          taken
      IpNativeRoutedStep c₀ st ev st' ∧ RoutedIds c₀ st (hostIds s.host) ev st' (hostIds host') ∧
      ∃ a host ev address, Host.arrive_local mem host' now out = ok (a, host) ∧
        CameInside mem c₀ h { s with host := host' } st' (callNow now) (cameBack m.toFrame) a host ev address ∧ BringsError a := by
  obtain ⟨taken, sent4, sent6, left, step, ids⟩ := at_.emit_inside forward holds queue before start leaves self
  refine ⟨taken, sent4, sent6, step, ids, ?_⟩
  have same := leaves.taken.out_wire
  have at_time : host'.now.val ≤ (callNow now).val := by rw [leaves.host_eq]
  rcases at_.self_message (holds.sound m (by simp)).own self with ⟨d, written, icmp, some_, own⟩ | ⟨p, x, written, own⟩
  · have key : frameKey m.toFrame = Whole.key4 m.bytes := frameKey4 (by rw [OwedMessage.toFrame, written.first])
    rw [key] at self
    rw [cameBack, key, show m.toFrame.bytes = m.bytes from rfl, ← same]
    exact left.arrive_icmp4 at_time (same ▸ written) icmp some_ own (same ▸ self)
  · have plain := encodes6_plain (written.encodes (protocolConfig6 h.host)) written.tail written.message
      (by rintro _ _ _ _ rfl; exact own) (by rintro _ _ rfl; exact own)
    have key : frameKey m.toFrame = Whole.key6 m.bytes := frameKey6 plain.long plain.version
    rw [key] at self
    rw [cameBack, key, show m.toFrame.bytes = m.bytes from rfl, ← same]
    exact left.arrive_icmp6 at_time (same ▸ plain) (same ▸ written.next) (same ▸ self)

/-- **The first message owed that has not begun to leave and is for the host itself leaves and arrives.** It is owed no more, which
is all that changes in what is owed. It brings the transports an ICMP error at most, and the host none of the routes, settings and
limits that it keeps. -/
theorem RoutedAt.owed_inside (laws : MemLaws mem) (at_ : RoutedAt mem c₀ h s st) (forward : s.host.now.val ≤ (callNow now).val)
    {i : Usize} (message : MessageAt mem s.host.icmp i.val f false)
    (before : ∀ j < i.val, ∀ g, MessageAt mem s.host.icmp j g false → ¬ st.ToSelf c₀ (callNow now).val (frameKey g).destination)
    (self : st.ToSelf c₀ (callNow now).val (frameKey f).destination) (length : out.length = f.bytes.length) :
    ∃ gone packet a host left, Host.emit_icmp_at mem s.host now i out = ok (gone, packet) ∧
      Host.arrive_local mem gone now packet = ok (a, host) ∧
      OwedWithout f st.q.owed left ∧ host.icmp.len.val + 1 = s.host.icmp.len.val ∧
      framesOwed mem host.icmp < framesOwed mem s.host.icmp ∧
      (routing host = routing s.host ∧ ((callNow now).val ≤ host.now.val ∧ host.now.val ≤ now.val) ∧ IpEffect.SameSettled s.host
          host ∧
        host.limit4 = s.host.limit4) ∧ BringsError a ∧
      ∃ taken sent4 sent6 ev address,
        let st' := { st with q := { st.q with owed := left, sent4, sent6 } }
        let sent := .inHost (callNow now).val (.out (callNow now).val { f with nextHop := (frameKey f).destination }) taken
        IpNativeRoutedStep c₀ st sent st' ∧ RoutedIds c₀ st (hostIds s.host) sent st' (hostIds gone) ∧
          CameInside mem c₀ h { s with host := gone } st' (callNow now) (cameBack f) a host ev address := by
  obtain ⟨older, m, newer, holds, place, rfl, start⟩ := message.split
  replace start : m.gone = 0 := by simpa using start
  have queue := at_.inv.owed.unique ⟨_, holds, rfl⟩
  obtain ⟨gone, packet, emitted, leaves⟩ := emit_icmp_at_leaves laws place holds at_.inv.icmpCountHalf forward length
  obtain ⟨taken, sent4, sent6, goes, ids, a, host, ev, address, arrived, came, brings⟩ :=
    at_.leaves_arrives forward holds queue (fun o there fresh => by
      obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem there
      exact before j (place ▸ inside) _ ⟨_, _, holds, (List.getElem?_append_left inside).trans (List.getElem?_eq_getElem inside),
        rfl, by simp [fresh]⟩) start leaves self
  have without : OwedWithout m.toFrame st.q.owed _ := ⟨older, m, newer, rfl, start, holds.sound, holds.begun, queue, rfl⟩
  obtain ⟨kept, limit4⟩ := arrive_local_rests arrived
  have low := kept.clock
  have high := kept.late
  have size : older.length + (newer.length + 1) = s.host.icmp.len.val := by simpa using holds.held_len
  have size' : older.length + newer.length = gone.icmp.len.val := by simpa using leaves.taken.holds.held_len
  have same : host.icmp.len.val = gone.icmp.len.val := came.left.inv.owed.messages.symm.trans
      (Owes.messages ⟨_, leaves.taken.holds, rfl⟩)
  rw [leaves.host_eq] at low high limit4
  exact ⟨gone, packet, a, host, _, emitted, arrived, without, by omega,
    by rw [came.left.inv.owed.framesOwed, at_.inv.owed.framesOwed]; exact without.fewer,
    ⟨came.routing.trans (by rw [leaves.host_eq]; rfl), ⟨low, high.trans (max_le (by dsimp only; rw [callNow_val]; omega) le_rfl)⟩,
      .trans (show IpEffect.SameSettled s.host gone by rw [leaves.host_eq]; rfl) kept.settled, limit4⟩, brings,
    taken, sent4, sent6, ev, address, goes, ids, came⟩

end IpLayerTop
