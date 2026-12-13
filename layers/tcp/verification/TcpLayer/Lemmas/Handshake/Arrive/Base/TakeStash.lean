import TcpLayer.Lemmas.Handshake.Arrive.Base.SynMtuFree
import TcpLayer.Lemmas.Handshake.Cookie.Stash.Take

/-! # `take` with the MTU in the stash, to a row that reads no MTU

`take_cookie_ack` takes an ACK without SYN and RST through `take` with the
device MTU in `cookie_ack_mtu`. Only `confirm_cookie` reads the stash, and it
returns on a row that is not LISTEN before it reads it
(`open_cookie_listener`). So when the segment's row reads no MTU (`RowQuiet`),
`take` on the host with any MTU in the stash is `take` on the host, with the
stash put on the host it leaves (`take_stash_of_rowQuiet`). The header
prediction looks the row up in the flow table, so this needs one connection
per segment: with two rows holding the segment's connection, the table may
name a passive SYN-RECEIVED row that its tick returns to LISTEN, where the
confirmation is seated at the stash's MTU (native run
`suite::cookie_stash_two_rows`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv (TcpStorageLaws)

set_option autoImplicit false

namespace TcpLayerArriveSynMtu

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- **`take` with `m` in the stash, to a row that reads no MTU, is `take`
with the stash put back**, and `take` keeps the stash. -/
theorem take_stash_of_rowQuiet (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns}
    {now : U64} {r : Arrived} (m : U32)
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (one : ∀ sp dp, TcpLayerFlow.OneConnection mem s.rows network sp dp)
    (quiet : ∀ eff s1 decoded sg, Tcp.step_clock mem s now = ok (eff, s1) →
      fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg → RowQuiet mem s1 network decoded eff)
    (h : Tcp.take mem s network bytes syns now = ok (r, s')) :
    Tcp.take mem (TcpLayerCookieStash.stash m s) network bytes syns now =
        ok (r, TcpLayerCookieStash.stash m s') ∧
      s'.cookie_ack_mtu = s.cookie_ack_mtu := by
  exact TcpLayerCookieStash.take_stash_of_rowQuiet_one mem laws m counted one quiet h

end TcpLayerArriveSynMtu
