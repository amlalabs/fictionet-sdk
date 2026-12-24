import StackProofs.Top.Glue.PollNativeOwedHopTaken4
import StackProofs.Top.Glue.PollInitialIfaceReadback

/-! # The first hop of an error about an address taken in: one that holds, one refused

The host is 10.0.0.1/24 and takes in 198.51.100.7. Two rows of its table reach 192.0.2.0/24, by
10.0.0.2 and, below it, by 10.0.0.3. The error leaves by 10.0.0.2. By 10.0.0.3, a router of an
equally long row, it may not. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop
open IpLayerBuild (initialWholeState)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

private def host : HostConfig := hostOf (initStackIpConfig 1500#usize false) [⟨0x0a000001#u32, 24#u8⟩] [] [] []
private def takes : TakenAddress := { v4 := some 0xc6336407#u32 }
private def far : U32 := 0xc0000201#u32
private def row (router : U32) : routes.Route4 := ⟨0xc0000200#u32, 24#u8, router, 1000#u64⟩
private def rows : List routes.Route4 := [row 0x0a000002#u32, row 0x0a000003#u32]
private def paths : HostPaths := (initialWholeState 4 4).paths
private def toFar : PathKey := ⟨false, natBytes 4 (0xc6336407#u32 : U32).val, natBytes 4 far.val, 0⟩

private theorem chosen : selectRoute4 rows far 5#u64 = some 0x0a000002#u32 := by decide

private theorem ordered : OrderedRoute4Match rows (addr4 toFar.destination) 5 (some 0x0a000002#u32) := by
  have fits : rows.length ≤ Usize.max := by simp only [rows, List.length_cons, List.length_nil]; scalar_tac
  have match_ := selectRoute4_ordered (.from rows fits) 2#usize far 5#u64
  rw [Slice.from_val, show rows.take (2#usize : Usize).val = rows from rfl, chosen] at match_
  rw [show addr4 toFar.destination = far.bv from addr4_natBytes far]
  exact match_

/-- The error goes to the router of the first of the two rows. -/
theorem taken4_error_by_first_row :
    OrderedFirstHopWithStatic (hostConfigTaking host takes) rows [] paths 5 toFar
      (natBytes 4 (0x0a000002#u32 : U32).val) :=
  orderedFirstHop_of_router4 rfl rfl ordered
    (.byDefault _ (by decide) (fun _ found => nomatch found) (List.mem_singleton.mpr rfl)
      (fun no => nomatch no.2.1) (by unfold LinkBroadcastLegal; decide))

/-- It may not go to the router of the second, which is no longer than the first. -/
theorem taken4_error_not_by_second_row :
    ¬ OrderedFirstHopWithStatic (hostConfigTaking host takes) rows [] paths 5 toFar
      (natBytes 4 (0x0a000003#u32 : U32).val) := by
  generalize there : natBytes 4 (0x0a000003#u32 : U32).val = hop
  intro first
  cases first with
  | onLink here => exact absurd here (by decide)
  | cached e _ found => cases found
  | static4 router _ _ _ row =>
    cases row.unique ordered
    exact absurd there (by decide)
  | static6 _ six => cases six
  | byDefault _ _ _ none_ =>
    have none4 : OrderedRoute4Match rows (addr4 toFar.destination) 5 none := none_
    exact nomatch none4.unique ordered

#print axioms taken4_error_by_first_row
#print axioms taken4_error_not_by_second_row

end StackGlue.Poll
