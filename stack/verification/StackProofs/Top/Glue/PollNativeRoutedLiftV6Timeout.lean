import StackProofs.Top.Glue.PollNativeRoutedLiftV6SendReport

/-! IPv6 reassembly timeout preserves the masked IPv4 routing fields. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedLiftV6Timeout

variable {R MB : Usize}

private theorem bind_v6a {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by rw [hx, bind_ok, hf]

/-- `v6.timed_out` commutes with clearing/restoring `redirect4_set` and `last4`. -/
theorem v6_timed_out_clearV4
    (host h' : StackHost R MB)
    (gathered : reasm.Reassembly (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
      (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize))
    (atIdx : Usize) (now : U64)
    (hRun : v6.timed_out (ipMem R MB) (clearV4Host host) gathered atIdx now = ok h') :
    v6.timed_out (ipMem R MB) host gathered atIdx now = ok (restoreV4Host host h') := by
  unfold v6.timed_out at hRun ⊢
  obtain ⟨sl, hsl, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hsl ?_
  obtain ⟨u, hu, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hu ?_
  obtain ⟨inv, hinv, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hinv ?_
  obtain ⟨i, hi, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hi ?_
  obtain ⟨tail, htail, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a htail ?_
  obtain ⟨o, ho, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a ho ?_
  cases o with
  | none =>
    obtain ⟨s0, hs0, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hs0 ?_
    exact v6_report_clearV4 host h' now sl.cast _ _ hRun
  | some p =>
    rcases p with ⟨protocol, upper⟩
    let report (h : StackHost R MB) := do
      let quote ← lift sl.zero_quote.to_slice
      v6.report (ipMem R MB) h now sl.cast (Array.make 3#usize [inv, quote, tail])
        { error := .V6TimeExceeded 1#u8, group := false }
    have reportReplay (run : report (clearV4Host host) = ok h') :
        report host = ok (restoreV4Host host h') := by
      obtain ⟨quote, read, run⟩ := Library.bind_ok_inv run
      exact bind_v6a read (v6_report_clearV4 host h' now sl.cast _ _ run)
    let inspect (h : StackHost R MB) := if upper < Slice.len tail then do
      let b ← tail.index_usize upper
      if (decide (b < 128#u8) || decide (b = 137#u8)) = true then ok h else report h
      else report h
    let onProtocol (h : StackHost R MB) (pr : U8) := match pr with
      | UScalar.mk (58#8) => inspect h
      | _ => report h
    change onProtocol (clearV4Host host) protocol = ok h' at hRun
    change onProtocol host protocol = ok (restoreV4Host host h')
    have classify (h : StackHost R MB) :
        onProtocol h protocol = if protocol = 58#u8 then inspect h else report h := by
      by_cases icmp : protocol = 58#u8
      · rw [icmp, ite_eq_left rfl]
        rfl
      · rw [ite_eq_right icmp]
        unfold onProtocol
        split
        · exact absurd rfl icmp
        · rfl
    rw [classify] at hRun ⊢
    by_cases icmp : protocol = 58#u8
    · rw [ite_eq_left icmp] at hRun ⊢
      by_cases fits : upper < Slice.len tail
      · simp only [inspect, ite_eq_left fits] at hRun ⊢
        obtain ⟨b, read, hRun⟩ := Library.bind_ok_inv hRun
        refine bind_v6a read ?_
        by_cases suppress : (decide (b < 128#u8) || decide (b = 137#u8)) = true
        · rw [ite_eq_left suppress, ok.injEq] at hRun
          rw [ite_eq_left suppress, ← hRun]
          rfl
        · rw [ite_eq_right suppress] at hRun ⊢
          exact reportReplay hRun
      · simp only [inspect, ite_eq_right fits] at hRun ⊢
        exact reportReplay hRun
    · rw [ite_eq_right icmp] at hRun ⊢
      exact reportReplay hRun

end RoutedLiftV6Timeout

end StackGlue.Poll
