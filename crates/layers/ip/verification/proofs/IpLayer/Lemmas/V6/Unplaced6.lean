import IpLayer.Lemmas.V6.Arrive.Arrived6
import IpLayer.Top.Fragment.Steps6
import IpLayer.Top.Routed.Arrival6
import IpLayer.Top.Routed.ExpireKey

/-! # The IPv6 fragment that finds no place

The first fragment of a datagram, while the reassemblies and the messages that wait past the ring have every slot:
`v6.gather` ends the reassemblies that are due and drops it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerReassemble IpLayerAcceptance.Runs IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines

set_option autoImplicit false
open scoped Classical

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st st1 : IpEvolvedState} {now : U64}
  {p : Slice U8} {header : fictionet_proto_ip.ipv6.Packet} {at_f : Usize} {f : fictionet_proto_ip.ipv6.Fragment}
  {start from_ : Usize} {data : Slice U8} {es : List IpNativeRoutedEv}

theorem RoutedAt.gather_unplaced (at_ : RoutedAt mem c₀ h s st) (clock : h.routes6 = [] ∨ s.host.now = now)
    (latest : (if now > s.host.now then now else s.host.now) = now) (cast : fictionet_interface_packets.LinkCast)
    {destination : U128} (to_ : destination6 (wire p.val) = natBytes 16 destination.val)
    (props : DecodeFragmentProps h.config h.addresses4 h.addresses6 h.groups4 h.groups6 p header at_f)
    (reads : GatherReads p header at_f f start from_ data) (piece : Piece6 p header at_f f start from_ data)
    (some_ : 0 < data.length) (near : at_f.val ≤ 128) (room : start.val + data.length ≤ s.reasm.data_max.val)
    (run : Ip.expire_key mem s (gatherKey header f) now = ok s1)
    (ended : ExpiredKey mem c₀ h now (keyOf (gatherKey header f)) s st es s1 st1)
    (asked : Ip.unplaced mem s1 (gatherKey header f) = ok true)
    (full : Whole.Unplaced st1.q (keyOf (gatherKey header f))) :
    Gathers6 mem c₀ h now s st cast p header at_f := by
  rw [piece.key_eq] at full
  have six : st1.q.six = st.q.six := by rw [ended.rest]
  have taken : st1.takenFor6 c₀ now (wire p.val) = st.takenFor6 c₀ now (wire p.val) :=
    takenFor6_same (ended.at_.host.trans at_.host.symm) (ended.at_.anyIp.trans at_.anyIp.symm)
      (ended.at_.routes6.trans at_.routes6.symm) six rfl now
  have walk : walked (hostConfigTaking h.host (st1.takenFor6 c₀ now (wire p.val))) (wire p.val) =
      .fragment at_f.val header.field.val := by rw [walked, walkFrom_taking]; exact props.walk_eq
  have still_full {q} (later : OnlyAged st1.q q) : Whole.Unplaced q
      (.v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) at_f.val)) := by
    rw [later]; exact full
  obtain ⟨before, st0, first, quiet, still, drop, left, same, routes, six', -⟩ :=
    ended.at_.recv6 (out := .none) (ended.idle.elim (fun none_ => none_.2 ▸ clock) fun some_ => .inr some_.2)
      (cast != .Unicast) to_
      (fun _ later => recv6_silent
        (fun _ _ accepted => by have := accepted.2.2; rw [walkFrom_taking, props.walk_eq] at this; cases this)
        fun position fragment => by
          obtain ⟨_, there⟩ := fragment.2.2.1
          rw [walkFrom_taking, props.walk_eq] at there
          cases there
          exact .inr (.inr (.inr (.inr (still_full later)))))
      fun _ later => .inl (.inr (.inr ⟨_, _, walk, queueable_taking.mpr props.queueable,
        .inr (.inr (.inr (still_full later)))⟩))
  rw [taken] at drop
  refine ⟨.Done, s1, _, st0, ?_, .dropped (ended.run.append first) (fun e inside => ?_) rfl drop left,
    by rw [same, ended.rest], routes.trans (by rw [ended.rest]), six'.trans six, by rw [ended.host]; rfl, ?_⟩
  · unfold v6.gather
    rw [v6_keep_unplaced reads some_ near room latest run asked, bind_ok]; rfl
  · exact (List.mem_append.mp inside).elim (ended.between e) (quiet e)
  · rcases ended.idle with ⟨rfl, rfl⟩ | ⟨-, clocked⟩
    · refine still.imp (fun none_ => ⟨rfl, fun e inside => ?_⟩) id
      obtain ⟨rfl, -⟩ := none_
      rw [List.mem_singleton.mp inside, (routedEv_shows _ _ _ _).2.2.2.2]
      rfl
    · exact .inr clocked

end IpLayerTop
