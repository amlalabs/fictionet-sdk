import IpLayer.Top.Inside.AtCall
import IpLayer.Top.Inside.HeaderSize
import IpLayer.Top.Inside.Writes4
import IpLayer.Top.Inside.Writes6

/-! # IP writes the datagram for the host itself that it gave a header -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerId4 IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {st : IpEvolvedState} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {rq : IpSend U32 Unit} {now : U64}

/-- **IP writes the datagram for the host itself** that it gave the header `head`, at the time `now` of the call, when the state
is `st'`. Its source is an address of the host as well. -/
theorem RoutedAt.wraps_inside (at_ : RoutedAt mem c₀ h s st) {st' : IpEvolvedState}
    (after : RoutedAt mem c₀ h { s with host := { s.host with now } } st')
    (settled : s.host.routes4_len ≠ 0#usize ∨ s.host.routes6_len ≠ 0#usize → s.host.now = now)
    (aged : st'.q.aged = now.val) (within : Machines.callNow now = now) {head : layer.Header (Frame U32)}
    (header : Ip.header_inside mem s rq = ok (.Now head)) (self : st'.ToSelf c₀ now.val (addrOf rq.destination)) {out : Slice U8}
    (size : out.length = head.requested.bytes.val) :
    (∃ host out' ev address q,
      WrittenInside mem c₀ h st' { s with host := { s.host with now } } rq head.len.val out host out' ev address q) ∧
      st'.ToSelf c₀ now.val (addrOf rq.source) := by
  have whole := (header_inside_size header).1
  have own_ (own : Host.takes_local mem s.host rq.source = ok true) : st'.ToSelf c₀ now.val (addrOf rq.source) :=
    have ⟨_, ran, is⟩ := at_.own_at_call after settled rq.source
    is.mp (Library.ok_inj (ran.symm.trans own))
  rw [whole.whole] at size
  cases to_ : rq.destination with
  | V4 da =>
    obtain ⟨_, _, _, reads, args, from_, own, most, sized⟩ := at_.inside_arguments4 after settled to_ header nofun
    have twenty : head.len.val = 20 := by
      rcases whole.family with ⟨_, _, _, _, is⟩ | ⟨_, _, six, -⟩
      · exact is
      · cases to_.symm.trans six
    have room := sized.fits
    rw [twenty] at size ⊢
    refine ⟨after.writes_inside4 aged within args reads from_ self size (by omega),
      own_ (own.resolve_right fun all => ?_)⟩
    have single := after.self_single4 (d := core.num.U32.from_be_bytes da) (by rwa [u32_from_be_bytes_wire, ← addrOf, ← to_])
    rw [all] at single
    exact absurd single (by decide)
  | V6 da =>
    obtain ⟨_, _, _, reads, args, from_, own, most, sized⟩ := at_.inside_arguments6 after settled to_ header nofun nofun
    have forty : head.len.val = 40 := by
      rcases whole.family with ⟨_, _, four, -⟩ | ⟨_, _, _, _, is⟩
      · cases to_.symm.trans four
      · exact is
    have room := sized.fits
    rw [forty] at size ⊢
    exact ⟨after.writes_inside6 aged within args reads from_ self size (by omega), own_ own⟩

end IpLayerTop
