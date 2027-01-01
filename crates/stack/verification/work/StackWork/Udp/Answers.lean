import FictionetLayerUdpCounted.Udp_Insts_Fictionet_coreLayerHoldsTuple_release
import
    FictionetLayerUdpCounted.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_header
import
    FictionetLayerUdpCounted.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_want
import
    FictionetLayerUdpCounted.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_wrap
import
    FictionetLayerUdpCounted.Udp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagram_50e5290769559aaa
import
    FictionetLayerUdpCounted.Udp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagram_de22c585ecaca209
import
    FictionetLayerUdpCounted.Udp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagram_4aad168ac57b760a
import StackWork.Udp.Bounds

/-! # The work of UDP's calls that only answer

`refused`, `held`, `held_refused`, `header`, `want`, `wrap` and `release`
do nothing but answer: one step each, for any state. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_udp

set_option autoImplicit false

namespace StackWork.Udp

/-- `refused` answers in one step. -/
theorem udp_refused_work {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _}
    {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta
    Clause0_Payload Clause0_Rows Clause0_Addresses) (_now : Std.U64) (_why :
    fictionet_interface_datagrams_with_ports.RecvError) :
    Bounded
        (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.refused memoryMemoryInst self _now _why) answerBound :=
  (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.refused.bounded memoryMemoryInst self _now _why).mono (by unfold answerBound; bound_le)

/-- `held` answers in one step. -/
theorem udp_held_work {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _} {Clause0_Rows
    : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M Clause0_Meta
    Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta Clause0_Payload
    Clause0_Rows Clause0_Addresses) :
    Bounded
        (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.held memoryMemoryInst self) answerBound :=
  (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.held.bounded memoryMemoryInst self).mono (by unfold answerBound; bound_le)

/-- `held_refused` answers in one step. -/
theorem udp_held_refused_work {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _}
    {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta
    Clause0_Payload Clause0_Rows Clause0_Addresses) (_why :
    fictionet_interface_datagrams_with_ports.RecvError) :
    Bounded
        (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.held_refused memoryMemoryInst self _why) answerBound :=
  (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.held_refused.bounded memoryMemoryInst self _why).mono (by unfold answerBound; bound_le)

/-- `header` answers in one step. -/
theorem udp_header_work {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _}
    {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta
    Clause0_Payload Clause0_Rows Clause0_Addresses) (_request : fictionet_core.layer.NoUnit) :
    Bounded
        (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.header memoryMemoryInst self _request) answerBound :=
  (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.header.bounded memoryMemoryInst self _request).mono (by unfold answerBound; bound_le)

/-- `want` answers in one step. -/
theorem udp_want_work {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _} {Clause0_Rows
    : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M Clause0_Meta
    Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta Clause0_Payload
    Clause0_Rows Clause0_Addresses) (_now : Std.U64) (_request : fictionet_core.layer.NoUnit) :
    Bounded
        (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.want memoryMemoryInst self _now _request) answerBound :=
  (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.want.bounded memoryMemoryInst self _now _request).mono (by unfold answerBound; bound_le)

/-- `wrap` answers in one step. -/
theorem udp_wrap_work {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _} {Clause0_Rows
    : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M Clause0_Meta
    Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta Clause0_Payload
    Clause0_Rows Clause0_Addresses) (_now : Std.U64) (_request : fictionet_core.layer.NoUnit) (_out
    : Slice Std.U8) :
    Bounded
        (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wrap memoryMemoryInst self _now _request _out) answerBound :=
  (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wrap.bounded memoryMemoryInst self _now _request _out).mono (by unfold answerBound; bound_le)

/-- `release` answers in one step. -/
theorem udp_release_work {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _}
    {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta
    Clause0_Payload Clause0_Rows Clause0_Addresses) (_now : Std.U64) (_refused : Option Unit) :
    Bounded (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerHoldsTuple.release
        memoryMemoryInst self _now _refused) answerBound :=
  (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerHoldsTuple.release.bounded
      memoryMemoryInst self _now _refused).mono (by unfold answerBound; bound_le)

end StackWork.Udp
