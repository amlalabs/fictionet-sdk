import FictionetStack.Groups.error_taken

/-! # DeliverIpHeld readback

The equation records the translated call directly. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

theorem deliver_ip_held_eq
  {U : Type _} (UpperInst : Upper U)
  (ip : fictionet_layer_ip.Ip IpArena (Array fictionet_layer_ip.Cidr4 4#usize)
  (Array fictionet_layer_ip.Cidr6 4#usize) (Array
  fictionet_layer_ip.routes.Route4 8#usize) (Array
  fictionet_layer_ip.routes.Route6 8#usize) (Array
  fictionet_layer_ip.reasm.Slot 4#usize) (Array Std.U8 40940#usize) (Array
  fictionet_layer_ip.icmp.Message 2#usize) (Array Std.U8 3000#usize) (Array
  fictionet_layer_ip.PathMtu4 61#usize) (Array fictionet_layer_ip.Pmtu6
  61#usize)) (upper : U) (now : Std.U64) :

  deliver_ip_held UpperInst ip upper now =
    ((do
      let o ←
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
          IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
          ip
      let (upper1, refused) ←
        match o with
        | none => ok (upper, none)
        | some record =>
          do
          let (o1, upper2) ← UpperInst.arrive upper now record
          let o2 ←
            match o1 with
            | none => ok none
            | some why =>
              do
              let o3 ←
                fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
                  IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
                  ip why
              ok (some o3)
          ok (upper2, o2)
      let b := core.option.Option.is_none refused
      let (ip1, upper2) ←
        if b
        then error_taken UpperInst ip upper1 now
        else ok (ip, upper1)
      let ip2 ←
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
          IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
          ip1 now refused
      ok (ip2, upper2)
    ) : Result ((fictionet_layer_ip.Ip IpArena (Array fictionet_layer_ip.Cidr4
    4#usize) (Array fictionet_layer_ip.Cidr6 4#usize) (Array
    fictionet_layer_ip.routes.Route4 8#usize) (Array
    fictionet_layer_ip.routes.Route6 8#usize) (Array
    fictionet_layer_ip.reasm.Slot 4#usize) (Array Std.U8 40940#usize) (Array
    fictionet_layer_ip.icmp.Message 2#usize) (Array Std.U8 3000#usize) (Array
    fictionet_layer_ip.PathMtu4 61#usize) (Array fictionet_layer_ip.Pmtu6
    61#usize)) × U)) := rfl

end StackEffect
