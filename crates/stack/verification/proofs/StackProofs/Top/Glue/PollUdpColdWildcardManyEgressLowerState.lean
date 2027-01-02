import StackProofs.Top.Glue.PollUdpColdWildcardManyPublicReceive
import StackProofs.Top.Glue.PollLowerStepReplay

/-! # What one native lower step does at Link, at IP and at the device

`InterfaceOf.lower_step` prepares Link's own frame, then IP's, and writes at
most one of them into the device's buffer. The two relations below name the
native calls on each branch, with what crossed Link's and IP's boundaries and
the frames the device was given. They read no transport state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams (SendRefusal)
open Machines Machines.Calls IpLayerTop
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D : Type}

/-- The native branch `tx.Stack.prepare_lower` took from `s` to `mid`, the frame
it planned, and what crossed Link's boundaries and IP's on the way. -/
inductive ColdWildcardLowerPrepared (s mid : stackOn! lm im) :
    Option tx.LowerStep → List PollLinkEv → List IpEv → Prop where
  /-- Neither Link nor IP has a frame. -/
  | idle
      (linkIdle : lm.takes.LayerInst.prepare s.link s.last_now = ok (none, mid.link))
      (ipIdle : (ipTakes im).LayerInst.prepare s.ip s.last_now = ok (none, mid.ip)) :
      ColdWildcardLowerPrepared s mid none [] []
  /-- Link has a frame of its own. -/
  | link {hd : layer.Header fictionet_interface_frames.Device}
      (linkReady : lm.takes.LayerInst.prepare s.link s.last_now = ok (some hd, mid.link))
      (ipSame : mid.ip = s.ip) :
      ColdWildcardLowerPrepared s mid (some (.Link { len := hd.len, frame_len := hd.len })) [] []
  /-- IP has a frame, and Link resolved its next hop. -/
  | ip {link : lm.State} {unit : layer.Header (fictionet_interface_packets.Frame U32)}
      {hd : layer.Header fictionet_interface_frames.Device} {total : Usize}
      (linkIdle : lm.takes.LayerInst.prepare s.link s.last_now = ok (none, link))
      (ipReady : (ipTakes im).LayerInst.prepare s.ip s.last_now = ok (some unit, mid.ip))
      (resolved : lm.takes.LayerInst.header link unit.requested = ok (.Now hd, mid.link))
      (size : total.val = hd.len.val + unit.len.val) :
      ColdWildcardLowerPrepared s mid
        (some (.Ip
          { link_len := hd.len
            total := total
            frame_len := if total < hd.least then hd.least else total
            request := unit.requested })) [] []
  /-- Link can never send IP's frame. IP drops it and Link is asked again. -/
  | refused {link headed : lm.State} {ip : StackDriven.IpState im}
      {unit : layer.Header (fictionet_interface_packets.Frame U32)} {why : SendRefusal}
      {next : Option (layer.Header fictionet_interface_frames.Device)}
      (linkIdle : lm.takes.LayerInst.prepare s.link s.last_now = ok (none, link))
      (ipReady : (ipTakes im).LayerInst.prepare s.ip s.last_now = ok (some unit, ip))
      (never : lm.takes.LayerInst.header link unit.requested = ok (.Never why, headed))
      (dropped : (ipTakes im).LayerInst.unsent ip s.last_now why = ok mid.ip)
      (again : lm.takes.LayerInst.prepare headed s.last_now = ok (next, mid.link)) :
      ColdWildcardLowerPrepared s mid (next.map fun hd => .Link { len := hd.len, frame_len := hd.len })
        [.above (.request unit.requested), .up (.never why)]
        [.down (.request unit.requested), .unsent why]
  /-- Link has to resolve the next hop first. IP keeps the frame and Link is
  asked again, now for its neighbour request. Or the lookup is put off: Link is not told of the hop, and IP waits for
  what the lower layers do next. A retry at a time is after the clock. It is the first one, or Link's next wake where
  the first names no time. Before the lookups have their turn, none takes a known neighbour's place. -/
  | deferred {link headed waiting : lm.State} {ip : StackDriven.IpState im}
      {unit : layer.Header (fictionet_interface_packets.Frame U32)} {first retry : layer.Retry}
      {next : Option (layer.Header fictionet_interface_frames.Device)}
      (linkIdle : lm.takes.LayerInst.prepare s.link s.last_now = ok (none, link))
      (ipReady : (ipTakes im).LayerInst.prepare s.ip s.last_now = ok (some unit, ip))
      (later : lm.takes.LayerInst.header link unit.requested = ok (.Later, headed))
      (wanted : lm.takes.LayerInst.want_retry headed s.last_now unit.requested = ok (some first, waiting) ∨
        waiting = headed ∧ first = .OnLowerProgress ∧ StackEffect.Tx.putOff mid.lookups)
      (again : lm.takes.LayerInst.prepare waiting s.last_now = ok (next, mid.link))
      (kept : (ipTakes im).LayerInst.deferred_for ip s.last_now retry = ok mid.ip)
      (after : ∀ target, retry = .At target → s.last_now.val < target.val)
      (chosen : retry = first ∨ first = .OnLowerProgress ∧
        ∃ wake, lm.takes.LayerInst.wake mid.link = ok wake ∧ retry = .At wake)
      (spares : s.lookups ≠ .Now → waiting = headed ∨
        fictionet_layer_link.Link.takes_known lm.mem headed unit.requested.next_hop = ok false) :
      ColdWildcardLowerPrepared s mid (next.map fun hd => .Link { len := hd.len, frame_len := hd.len })
        [] [.deferred (callTime s.last_now)]

/-- One native `InterfaceOf.lower_step`: its preparation, its one device
request, and the octets it wrote. The last index is the frames sent. Octets of
the device's buffer behind the frame are left as they were. -/
inductive ColdWildcardLowerCrossed (driver : device.Device D) (now : fictionet_core.Time)
    (s out : stackOn! lm im) (dev : D) :
    D → iface.Went → List PollLinkEv → List IpEv → List (List U8) → Prop where
  /-- Nothing to send. The device is not asked. -/
  | nothing {linkCrossed ipCrossed} (prepared : ColdWildcardLowerPrepared s out none linkCrossed ipCrossed) :
      ColdWildcardLowerCrossed driver now s out dev dev .Nothing linkCrossed ipCrossed []
  /-- The device has no buffer, or one too short. The prepared frame stays. -/
  | full {linkCrossed ipCrossed plan} {len : Usize} {raw : Option (Slice U8)} {back : Option (Slice U8) → D}
      (prepared : ColdWildcardLowerPrepared s out (some plan) linkCrossed ipCrossed)
      (length : tx.LowerStep.frame_len plan = ok len)
      (transmit : driver.transmit dev now len = ok (raw, back))
      (unavailable : raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < len) :
      ColdWildcardLowerCrossed driver now s out dev (back raw) .Full linkCrossed ipCrossed []
  /-- Link's own frame is sent. -/
  | link {linkCrossed ipCrossed} {mid : stackOn! lm im} {len : Usize} {buf bytes body wire : Slice U8}
      {back : Option (Slice U8) → D} {dev' : D}
      (prepared : ColdWildcardLowerPrepared s mid (some (.Link { len, frame_len := len })) linkCrossed ipCrossed)
      (transmit : driver.transmit dev now len = ok (some buf, back))
      (enough : len.val ≤ buf.length)
      (part : body.val = buf.val.take len.val)
      (emitted : lm.takes.LayerInst.emit mid.link s.last_now body = ok (out.link, wire))
      (wireLength : wire.length = len.val)
      (progress : (ipTakes im).LayerInst.lower_progress mid.ip = ok out.ip)
      (written : bytes.val = wire.val ++ buf.val.drop len.val)
      (send : driver.send (back (some bytes)) = ok dev')
      (lookups : out.lookups = mid.lookups) :
      ColdWildcardLowerCrossed driver now s out dev dev' .Sent
        (linkCrossed ++ [.down (.unit () wire.val)]) ipCrossed [wire.val]
  /-- IP's frame is sent: IP writes the packet, Link puts its header in front,
  and zeros fill a short Ethernet frame. -/
  | ip {mid : stackOn! lm im} {plan : tx.IpOnlyPlan} {buf bytes body packet framed wire : Slice U8}
      {back : Option (Slice U8) → D} {dev' : D}
      (prepared : ColdWildcardLowerPrepared s mid (some (.Ip plan)) [] [])
      (transmit : driver.transmit dev now plan.frame_len = ok (some buf, back))
      (enough : plan.frame_len.val ≤ buf.length)
      (part : body.val = (buf.val.take plan.total.val).drop plan.link_len.val)
      (emitted : (ipTakes im).LayerInst.emit mid.ip s.last_now body = ok (out.ip, packet))
      (framedIs : framed.val = buf.val.take plan.link_len.val ++ packet.val)
      (wrapped : lm.takes.LayerInst.wrap mid.link s.last_now plan.request framed = ok (out.link, wire))
      (wireLength : wire.length = plan.total.val)
      (carries : wire.val.drop plan.link_len.val = packet.val)
      (written : bytes.val = wire.val ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8 ++
        buf.val.drop plan.frame_len.val)
      (send : driver.send (back (some bytes)) = ok dev')
      (lookups : out.lookups = mid.lookups) :
      ColdWildcardLowerCrossed driver now s out dev dev' .Sent
        [.above (.unit plan.request packet.val),
          .down (.unit () (wire.val ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8))]
        [.down (.unit plan.request packet.val)]
        [wire.val ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8]

variable {E : Type} {linkBase : lm.State} {mtu : U32}

/-- The lower state a native lower call returns: the reached Link and IP
relations over the logs and histories they had, with the new events and what
crossed appended in order. Every event is timed at the poll's clock. Only
Link, IP, the cached Link deadline and the turn of the lookups can change. -/
structure ColdWildcardLowerReturn (pack : LinkBundlePack linkBase mtu E)
    (ipCfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4)
    (g4 : List U32) (g6 : List U128) (six : StartSix)
    (ctor : FictionetSpec.Ip.Host.Whole.State → Prop)
    (start final : stackOn! lm im)
    (linkLog : List E) (linkHistory : List PollLinkEv)
    (ipLog : List IpNativeRoutedEv) (ipHistory : List IpEv)
    (linkEvents : List E) (linkCrossed : List PollLinkEv)
    (ipEvents : List IpNativeRoutedEv) (ipCrossed : List IpEv) : Prop where
  lower : ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor final
    (linkLog ++ linkEvents) (linkHistory ++ linkCrossed) (ipLog ++ ipEvents) (ipHistory ++ ipCrossed)
  linkAt : pack.r₁.At (pack.r₁.clock linkLog start.last_now) linkEvents
  linkOnTime : OnTime pack.r₁ linkLog linkEvents
    (pack.r₁.clock linkLog start.last_now) (pack.r₁.clock linkLog start.last_now)
  ipAt : (ipOwnClockRfc ipCfg e4 g4 g6 six).At (callTime start.last_now) ipEvents
  ipOnTime : OnTime (ipOwnClockRfc ipCfg e4 g4 g6 six) ipLog ipEvents
    (callTime start.last_now) (callTime start.last_now)
  stack : final = { start with
    link := final.link, ip := final.ip, link_due := final.link_due, lookups := final.lookups, own_last := final.own_last,
    sent := final.sent }
  ready : LowerStackReady final

end StackGlue.Poll
