import StackProofs.Acceptance.WrongHop

/-! # A stack that an ICMP Redirect sends to the wrong station

The program of `WrongHop.lean`: the datagram to 198.51.100.5 goes by the router 192.0.2.7. A frame came before with a Redirect
to 192.0.2.8. From 192.0.2.7 and for 198.51.100.5 it moves the datagram to the station of 192.0.2.8 (`follows`). It does not from
192.0.2.9, which is no router of this host, nor for 198.51.100.6, nor when it ends before the address it is for
(`wrong_station_after`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip.given (GivenRoute)

set_option autoImplicit false

namespace StackAccept

/-- 192.0.2.`router` says that 192.0.2.1 reaches 198.51.100.`about` by 192.0.2.8. -/
def redirectTo8 (router about : U8) : List U8 :=
  [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, router, 8#u8, 0#u8,
    69#u8, 0#u8, 0#u8, 56#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 1#u8, 0#u8, 0#u8,
    192#u8, 0#u8, 2#u8, router, 192#u8, 0#u8, 2#u8, 1#u8,
    5#u8, 1#u8, 0#u8, 0#u8, 192#u8, 0#u8, 2#u8, 8#u8,
    69#u8, 0#u8, 0#u8, 31#u8, 0#u8, 0#u8, 64#u8, 0#u8, 64#u8, 17#u8, 0#u8, 0#u8,
    192#u8, 0#u8, 2#u8, 1#u8, 198#u8, 51#u8, 100#u8, about,
    4#u8, 0#u8, 0#u8, 53#u8, 0#u8, 11#u8, 0#u8, 0#u8]

/-- Each of the frames here carries the IPv4 packet behind its Ethernet header. -/
theorem carries_ipv4 : ∀ frame ∈
    [redirectTo8 7#u8 5#u8, redirectTo8 9#u8 5#u8, redirectTo8 7#u8 6#u8, (redirectTo8 7#u8 5#u8).take 58],
    _root_.Link.Eth.carried (frame.map _root_.Link.ofWire) =
      some (_root_.Link.Eth.etherTypeIPv4, (frame.drop 14).map _root_.Link.ofWire) := by
  decide +kernel

/-- The Redirect of that router for this destination is followed. -/
theorem follows (clock : Int) :
    GoesBy [redirectTo8 7#u8 5#u8] [(3221225985, 24)] [byRouter] clock 3221225985 3325256709 3221225992 :=
  ⟨3221225991, .inr ⟨not_straight, byRouter, List.mem_singleton.mpr rfl, route_leads _, value_there.symm, fun _ mem _ => by
      rw [List.mem_singleton.mp mem]⟩,
    .inr ⟨not_straight, .single ⟨_, List.mem_singleton.mpr rfl, _, carries_ipv4 _ List.mem_cons_self, by decide +kernel⟩⟩⟩

/-- The program once `frame` came: it gave the route and named both stations. -/
def afterFrame (frame : List U8) : Program :=
  { limit := 1514#usize, now := 0, routes := [byRouter], got := [(0, frame)]
    named := [(3221225991, (stationOf 7#u8).val), (3221225992, (stationOf 8#u8).val)] }

/-- A poll in which nothing came, of an interface that holds 192.0.2.1/24. -/
def quietPoll : Step where
  call := .poll ⟨0#u64⟩ .None
  now := 0
  read := []
  wrote := [datagramTo 8#u8]
  refused := []
  addressing :=
    { v4 := Std.Array.repeat 8#usize ⟨3221225985#u32, 24#u8⟩, n4 := 1#usize
      v6 := Std.Array.repeat 8#usize ⟨0#u128, 0#u8⟩, n6 := 0#usize
      routing := fictionet_layer_ip.given.Routing.NONE }

/-- None of these three is: the datagram may not go to the station of 192.0.2.8. -/
theorem wrong_station_after {frame : List U8}
    (which : frame ∈ [redirectTo8 9#u8 5#u8, redirectTo8 7#u8 6#u8, (redirectTo8 7#u8 5#u8).take 58]) :
    ¬ RightStation (afterFrame frame) quietPoll [] (datagramTo 8#u8) := by
  refine to_other_station (came := [frame]) rfl rfl (by decide) rfl ?_ ?_ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at which
  · rcases which with rfl | rfl | rfl <;> decide +kernel
  · rintro to_ ⟨_, mem, packet, carries, told⟩
    cases List.mem_singleton.mp mem
    have read := (carries_ipv4 frame (by rcases which with rfl | rfl | rfl <;> simp)).symm.trans carries
    rcases which with rfl | rfl | rfl <;>
      (obtain rfl := (Prod.mk.inj (Option.some.inj read)).2
       obtain ⟨-, -, -, from_, -, -, about⟩ := told
       revert from_ about; decide +kernel)

end StackAccept

#print axioms StackAccept.wrong_station_after
