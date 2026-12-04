import RestsOnFoundations
import LinkArpEncode
import LinkEthDecode
import LinkNdSender

/-! The release theorems of the library `protoLink`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  LinkArpEncode.encode_refines
  LinkEthDecode.decode_refines
  LinkNdSender.sent_header_accepts
  LinkNdSender.sent_header_refuses
  LinkNdSender.sent_prefix_accepts
  LinkNdSender.sent_prefix_refuses
