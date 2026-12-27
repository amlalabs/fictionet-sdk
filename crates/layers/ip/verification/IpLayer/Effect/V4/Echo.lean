import FictionetLayerIp
import IpLayer.Lemmas.Arrive.HostMoves
import IpLayer.Top.Join.OwedSameLimit4

/-! An IPv4 Echo Reply is sent directly to the source of an allowed request. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Check the directly addressed reply target and the reply's source, cap the data,
and send the answer. -/
def directEchoReply (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (header : fictionet_proto_ip.ipv4.Header)
    (request : fictionet_proto_ip.icmp.Echo) (data : Slice U8) :
    Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) := do
  let forbidden ← v4.reply_target_forbidden mem host header.source
  if forbidden then ok host else
  let admitted ← Host.sends_from4 mem host header.destination
  if admitted then
    let slot ← lift (core.num.Usize.saturating_sub host.icmp.size v4.HEADER)
    let path ← lift (UScalar.cast .Usize host.payload_max.fst)
    let limit ← if path < slot then ok path else ok slot
    let room ← lift (core.num.Usize.saturating_sub limit 8#usize)
    let replyData ← (if data.len > room then
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
          data { «end» := room }
      else ok data)
    v4.send mem host (header.destination, header.source) (.V4EchoReply request) replyData
  else ok host

/-- An Echo request is silent for a this-network source, or uses `directEchoReply`
with its payload. `echo_effect` relates those branches to the translated call. -/
theorem echo_effect (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (header : fictionet_proto_ip.ipv4.Header)
    (request : fictionet_proto_ip.icmp.Echo) (packet : Slice U8) (network : U32)
    (readSource : header.source >>> 24#i32 = ok network) :
    v4.echo mem host header request packet =
      if network = 0#u32 then ok host else (do
        let start ← header.header_len + 8#usize
        let data ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
          packet { start, «end» := header.total_len }
        directEchoReply mem host header request data) := by
  unfold v4.echo
  rw [readSource, bind_ok]
  rfl

end IpEffect

/-! ### What these calls may do to the host -/

namespace IpLayerMoves

open IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

theorem v4_echo_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (hd : fictionet_proto_ip.ipv4.Header)
    (request : fictionet_proto_ip.icmp.Echo) (p : Slice U8) :
    v4.echo mem h hd request p =
      Std.bind (v4.echo mem h hd request p) (fun r => ok (withOwedSameLimit4 h r)) := by
  unfold v4.echo
  frame_steps closing (v4_send_same_limit4 _ _ _ _ _)

end IpLayerMoves
