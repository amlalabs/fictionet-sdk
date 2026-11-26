import RfcRequirements.Command
import TcpProtoSpec
import TcpProtoSpec.Endpoint

/-! # RFC 3168

ECN for TCP (sections 5 and 6.1): every sentence with a BCP 14 MUST, SHALL, SHOULD, REQUIRED or
RECOMMENDED, in the sections listed. Rows as in `RfcRequirements/Command.lean`.
-/

#rfc_document "RFC 3168" "rfc3168.txt" "upper" "5" "6.1"

#rfc_requirement "RFC 3168" "§5 s10"
  "Protocols and senders that only require a single ECT codepoint SHOULD use ECT(0)." => not_applicable "RFC 3168 §5: the ECT codepoint is chosen by the IP layer; TCP's sent segment records only whether ECT is set"

#rfc_requirement "RFC 3168" "§5 s33"
  "Upon the receipt by an ECN-Capable transport of a single CE packet, the congestion control algorithms followed at the end-systems MUST be essentially the same as the congestion control response to a *single* dropped packet." => stated TcpProtoSpec.EcnResponseOk TcpProtoSpec.reducedThisWindow TcpProtoSpec.congestionSignal

#rfc_requirement "RFC 3168" "§5 s40"
  "For a router, the CE codepoint of an ECN-Capable packet SHOULD only be set if the router would otherwise have dropped the packet as an indication of congestion to the end nodes." => not_applicable "RFC 3168 §5: 'For a router'; not an end-host requirement"

#rfc_requirement "RFC 3168" "§5 s50"
  "Specifications for PHBs MAY provide more specifics on how a compliant implementation is to choose between setting CE and dropping a packet, but this is NOT REQUIRED." => not_applicable "RFC 3168 §5: about 'Specifications for PHBs' ('this is NOT REQUIRED'); no requirement on TCP"

#rfc_requirement "RFC 3168" "§5 s51"
  "A router MUST NOT set CE instead of dropping a packet when the drop that would occur is caused by reasons other than congestion or the desire to indicate incipient congestion to end nodes (e.g., a diffserv edge node may be configured to unconditionally drop certain classes of traffic to prevent them from entering its diffserv domain)." => not_applicable "RFC 3168 §5: 'A router MUST NOT set CE'; not an end-host requirement"

#rfc_requirement "RFC 3168" "§5.2 s2"
  "To ensure the reliable delivery of the congestion indication of the CE codepoint, an ECT codepoint MUST NOT be set in a packet unless the loss of that packet in the network would be detected by the end nodes and interpreted as an indication of congestion." => stated TcpProtoSpec.SendRules

#rfc_requirement "RFC 3168" "§5.2 s5"
  "We believe that this aspect is still the subject of research, so this document specifies that at this time, \"pure\" ACK packets MUST NOT indicate ECN-Capability." => stated TcpProtoSpec.SendRules

#rfc_requirement "RFC 3168" "§5.3 s2"
  "Reassembly of a fragmented packet MUST NOT lose indications of congestion." => not_applicable "RFC 3168 §5.3: 'Reassembly of a fragmented packet' is done by the IP layer, not TCP"

#rfc_requirement "RFC 3168" "§5.3 s3"
  "In other words, if any fragment of an IP packet to be reassembled has the CE codepoint set, then one of two actions MUST be taken:" => not_applicable "RFC 3168 §5.3: IP reassembly ('if any fragment of an IP packet to be reassembled'), not TCP"

#rfc_requirement "RFC 3168" "§5.3 s5"
  "However, this MUST NOT occur if any of the other fragments contributing to this reassembly carries the Not-ECT codepoint." => not_applicable "RFC 3168 §5.3: IP reassembly, not TCP"

#rfc_requirement "RFC 3168" "§5.3 s8"
  "Reassembly of a fragmented packet MUST NOT change the ECN codepoint when all of the fragments carry the same codepoint." => not_applicable "RFC 3168 §5.3: IP reassembly, not TCP"

#rfc_requirement "RFC 3168" "§5.3 s14"
  "In situations where more precise reassembly behavior would be required, protocol specifications SHOULD instead specify that DF MUST be set in all ECN-capable packets sent by the protocol." => not_applicable "RFC 3168 §5.3: addressed to 'protocol specifications' that need precise reassembly; no requirement on this TCP"

#rfc_requirement "RFC 3168" "§6.1.1 s19"
  "Otherwise, it MUST NOT send an ECN-setup SYN-ACK packet." => stated TcpProtoSpec.SendRules

#rfc_requirement "RFC 3168" "§6.1.1 s20"
  "* A host MUST NOT set ECT on data packets unless it has sent at least one ECN-setup SYN or ECN-setup SYN-ACK packet, and has received at least one ECN-setup SYN or ECN-setup SYN-ACK packet, and has sent no non-ECN-setup SYN or non-ECN-setup SYN-ACK packet." => stated TcpProtoSpec.ecnMayMark TcpProtoSpec.SendRules

#rfc_requirement "RFC 3168" "§6.1.1 s21"
  "If a host has received at least one non-ECN-setup SYN or non-ECN-setup SYN-ACK packet, then it SHOULD NOT set ECT on data packets." => stated TcpProtoSpec.EctKeptOffOk

#rfc_requirement "RFC 3168" "§6.1.1 s22"
  "* If a host ever sets the ECT codepoint on a data packet, then that host MUST correctly set/clear the CWR TCP bit on all subsequent packets in the connection." => stated TcpProtoSpec.cwrPending TcpProtoSpec.SendRules TcpProtoSpec.CwndReducedOk

#rfc_requirement "RFC 3168" "§6.1.1 s23"
  "* If a host has sent at least one ECN-setup SYN or ECN-setup SYN- ACK packet, and has received no non-ECN-setup SYN or non-ECN- setup SYN-ACK packet, then if that host receives TCP data packets with ECT and CE codepoints set in the IP header, then that host MUST process these packets as specified for an ECN- capable connection." => stated TcpProtoSpec.ecnRequired TcpProtoSpec.RecvOk TcpProtoSpec.eceOn

#rfc_requirement "RFC 3168" "§6.1.1 s24"
  "* A host that is not willing to use ECN on a TCP connection SHOULD clear both the ECE and CWR flags in all non-ECN-setup SYN and/or SYN-ACK packets that it sends to indicate this unwillingness." => missing

#rfc_requirement "RFC 3168" "§6.1.1 s25"
  "Receivers MUST correctly handle all forms of the non-ECN-setup SYN and SYN-ACK packets." => stated TcpProtoSpec.Segment.isNonEcnSetup TcpProtoSpec.RecvOk

#rfc_requirement "RFC 3168" "§6.1.1 s26"
  "* A host MUST NOT set ECT on SYN or SYN-ACK packets." => stated TcpProtoSpec.SendRules

#rfc_requirement "RFC 3168" "§6.1.2 s2"
  "When only one ECT codepoint is needed by a sender for all packets sent on a TCP connection, ECT(0) SHOULD be used." => not_applicable "RFC 3168 §6.1.2: the ECT codepoint is chosen by the IP layer; TCP's sent segment records only whether ECT is set"

#rfc_requirement "RFC 3168" "§6.1.2 s6"
  "The sending TCP SHOULD NOT increase the congestion window in response to the receipt of an ECN-Echo ACK packet." => stated TcpProtoSpec.EcnNoIncreaseOk

#rfc_requirement "RFC 3168" "§6.1.2 s17"
  "Therefore, the sending TCP MUST reset the retransmit timer on receiving the ECN-Echo packet when the congestion window is one." => stated TcpProtoSpec.EceTimerOk TcpProtoSpec.TimerManagedOk

#rfc_requirement "RFC 3168" "§6.1.2 s23"
  "Thus, the CWR bit in the TCP header SHOULD NOT be set on retransmitted packets." => stated TcpProtoSpec.CwrRetransmitOk

#rfc_requirement "RFC 3168" "§6.1.2 s24"
  "When the TCP data sender is ready to set the CWR bit after reducing the congestion window, it SHOULD set the CWR bit only on the first new data packet that it transmits." => stated TcpProtoSpec.SendRules TcpProtoSpec.cwrPending

#rfc_requirement "RFC 3168" "§6.1.4 s1"
  "For the current generation of TCP congestion control algorithms, pure acknowledgement packets (e.g., packets that do not contain any accompanying data) MUST be sent with the not-ECT codepoint." => stated TcpProtoSpec.SendRules

#rfc_requirement "RFC 3168" "§6.1.5 s1"
  "This document specifies ECN-capable TCP implementations MUST NOT set either ECT codepoint (ECT(0) or ECT(1)) in the IP header for retransmitted data packets, and that the TCP data receiver SHOULD ignore the ECN field on arriving data packets that are outside of the receiver's current window." => stated TcpProtoSpec.SendRules TcpProtoSpec.CeInWindowOk

#rfc_requirement "RFC 3168" "§6.1.5 s11"
  "To prevent such a denial-of-service attack, we specify that a legitimate TCP data sender MUST NOT set an ECT codepoint on retransmitted data packets, and that the TCP data receiver SHOULD ignore the CE codepoint on out-of-window packets." => stated TcpProtoSpec.SendRules TcpProtoSpec.CeInWindowOk

#rfc_requirement "RFC 3168" "§6.1.6 s4"
  "Therefore, the TCP data sender MUST NOT set either an ECT codepoint or the CWR bit on window probe packets." => stated TcpProtoSpec.SendRules

#rfc_requirement "RFC 3168" "§6.1.6 s6"
  "Therefore, if a window probe arrives with the CE codepoint set, then the receiver SHOULD respond to the ECN indications." => stated TcpProtoSpec.RecvOk

#rfc_requirements "RFC 3168"
