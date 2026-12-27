import ProtoTcpWork.Loops.SegmentOptionsReceivedGeneralLoop
import ProtoTcpWork.Loops.SegmentPutHeaderLoop
import ProtoTcpWork.Loops.SegmentPutOptionsLoop
import ProtoTcpWork.Loops.SegmentSackBlocksLoop
import ProtoTcpWork.Loops.SegmentSackSumLoop
import ProtoTcpWork.Put32
import ProtoTcpWork.Record
import ProtoTcpWork.Calls.SegmentChecksumOk
import ProtoTcpWork.Calls.SegmentOptionsReceivedGeneral
import ProtoTcpWork.Calls.SegmentOptionsReceived
import ProtoTcpWork.Calls.SegmentDecodeReceived
import ProtoTcpWork.Calls.SackCount
import ProtoTcpWork.Calls.SegmentPut16
import ProtoTcpWork.Calls.SegmentPut64
import ProtoTcpWork.Calls.SegmentSackSum
import ProtoTcpWork.Calls.SegmentOptionsSum
import ProtoTcpWork.Calls.SegmentPutOptions
import ProtoTcpWork.Calls.SegmentPutHeader
import ProtoTcpWork.Calls.SegmentHeaderSum
import ProtoTcpWork.Calls.SegmentBegin
import ProtoTcpWork.Calls.SegmentSeal
import ProtoTcpWork.Calls.SegmentBeginEstablished
import ProtoTcpWork.Calls.SegmentWrite

/-! The TCP segment codec's work bounds over its counted twins (docs/writing-proofs.md 9.6). -/
