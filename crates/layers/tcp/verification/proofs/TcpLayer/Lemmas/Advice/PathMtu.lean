import TcpLayer.Effect.Icmp.PathMtu
import TcpLayer.Lemmas.Advice.Advised

/-! # A reported path MTU on a row that owes negative advice

`Conn::path_mtu` neither reads nor writes the advice flag. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect

set_option autoImplicit false

namespace TcpLayerTopAdviceEntry

theorem path_mtu_advised {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row reduced : conn.Conn B E} {mtu : U32} {total ihl : U16}
    (run : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok reduced) :
    icmp.Conn.path_mtu bR bM eR eM (advised row) mtu total ihl = ok (advised reduced) := by
  have reads {answer : Option U32} (read : PathReported row mtu total ihl answer) :
      PathReported (advised row) mtu total ihl answer := by
    cases read with
    | given direct => exact .given direct
    | unquoted v4 zero noTotal => exact .unquoted v4 zero noTotal
    | plateau v4 zero quoted current below => exact .plateau v4 zero quoted current below
  refine (path_mtu_effect ..).mpr ?_
  cases (path_mtu_effect ..).mp run with
  | unreported read => exact .unreported (reads read)
  | belowFloor read below => exact .belowFloor (reads read) below
  | noRoom read floor full => exact .noRoom (reads read) floor full
  | written read floor room raw mss window =>
    refine .written (reads read) floor room raw mss ?_
    cases window with
    | kept notBelow => exact .kept notBelow
    | beforeData below before lowered => exact .beforeData below before lowered
    | afterSyn below after acked lowered => exact .afterSyn below after acked lowered
    | afterData below after acked => exact .afterData below after acked

#print axioms path_mtu_advised

end TcpLayerTopAdviceEntry
