import IpLayer.Lemmas.Queue.Fragmentation4
import IpLayer.Lemmas.Queue.SameWay
import IpLayer.Lemmas.V6.Send.V6BuildIcmp6
import IpLayer.Lemmas.V6.Send.Written6
import IpLayer.Top.Runs.FirstFragment

/-! # A message owed is one datagram, whole or in fragments

`Written4.datagram`, `Written6.datagram`: before, they are the datagram as the rules fragment it. -/

open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerQueue.OwedMessage

variable {m : OwedMessage}

/-- An ICMPv4 message that has not begun to leave is one datagram. -/
theorem _root_.IpLayerTop.Written4.datagram {cfg : HostConfig} {d : Ipv4Datagram} (written : Written4 d m.bytes) (sound : m.Sound)
    (start : m.gone = 0) : IsDatagram cfg m.toFrame m.frames := by
  have version : byteAt m.bytes 0 / 16 = 4 := by rw [written.first]
  obtain ⟨-, -, -, more, offset, -⟩ := meaning4_reads written.encodes.fields.meaning
  refine ⟨by simpa only [frameKey4 (f := m.toFrame) version, Whole.key4, Bool.false_eq_true, ↓reduceIte] using
    show Whole4 m.bytes from ⟨more ▸ written.whole.2, offset ▸ written.whole.1⟩, ?_⟩
  by_cases whole : m.piece = 0
  · exact .inl (frames_whole whole)
  have cut := sound.way
  rw [ite_eq_right whole] at cut
  have four : m.nextHop.length = 4 := cut.datagram.elim And.left fun ⟨_, six, _⟩ => by unfold v6Version at six; omega
  have two := cut.two
  simp only [header, four, ↓reduceIte] at two
  exact .inr (.inl ⟨max 68 (20 + m.piece), d, ⟨written.encodes, by rw [written.tos]; exact sound.service⟩,
    cut.carries4 whole start four written.encodes written.first written.df written.whole written.tos (le_max_left ..)
        (le_max_right ..)
      (max_lt (by have := cut.large four; omega) two)⟩)

/-- An ICMPv6 message that has not begun to leave is one datagram. -/
theorem _root_.IpLayerTop.Written6.datagram {cfg : HostConfig} {p : Ipv6Packet} {x : Icmp6Message} (written : Written6 p x m.bytes)
    (own : OwnMessage6 x) (sound : m.Sound) (start : m.gone = 0) : IsDatagram cfg m.toFrame m.frames := by
  have encodes := written.encodes (protocolConfig6 cfg)
  have version := IpLayerOwedSource.encodes6_version encodes
  refine ⟨by simp only [frameKey6 (f := m.toFrame) (Witness.encodes6_len encodes) version, Whole.key6, ↓reduceIte, written.next]; decide, ?_⟩
  by_cases whole : m.piece = 0
  · exact .inl (frames_whole whole)
  have cut := sound.way
  rw [ite_eq_right whole] at cut
  have traffic : v6TrafficClass m.bytes = 0 := cut.datagram.elim (fun ⟨_, formed, _⟩ => by have := formed.2.1; omega) (·.2.2)
  exact .inr (.inr ⟨sound.service.trans (IpLayerV6.trafficClass6_of_v6TrafficClass_zero _ traffic).symm, max 1280 (48 + m.piece), _,
    written.carries own cut whole start (le_max_left ..) (le_max_right ..)⟩)

end IpLayerQueue.OwedMessage
