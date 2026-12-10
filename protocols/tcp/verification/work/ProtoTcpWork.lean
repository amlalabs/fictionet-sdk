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

/-! The TCP segment codec's work bounds over its counted twins (docs/proofs.md 9.6). -/
