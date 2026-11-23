import RfcRequirements.Command
import DhcpBehavior
import DhcpProtoSpec

/-! # RFC 2131

DHCP: every sentence with a BCP 14 MUST, SHALL, SHOULD, REQUIRED or RECOMMENDED.

Each row: the requirement's ID and its text, as `#rfc_document` finds them
in `rfc/texts/rfc2131.txt`, then the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason (see `RfcRequirements/Command.lean`).
-/

#rfc_document "RFC 2131" "rfc2131.txt" "upper"

#rfc_requirement "RFC 2131" "§1.4 s3"
  "o \"MUST\"" => not_applicable "RFC 2131 §1.4: defines the keyword 'MUST' among the words that are used to define the significance of particular requirements; it places no requirement on anyone"

#rfc_requirement "RFC 2131" "§1.4 s4"
  "This word or the adjective \"REQUIRED\" means that the item is an absolute requirement of this specification." => not_applicable "RFC 2131 §1.4: defines the keyword 'MUST' ('This word or the adjective REQUIRED means ...') among the words that are used to define the significance of particular requirements; it places no requirement on anyone"

#rfc_requirement "RFC 2131" "§1.4 s5"
  "o \"MUST NOT\"" => not_applicable "RFC 2131 §1.4: defines the keyword 'MUST NOT' among the words that are used to define the significance of particular requirements; it places no requirement on anyone"

#rfc_requirement "RFC 2131" "§1.4 s7"
  "o \"SHOULD\"" => not_applicable "RFC 2131 §1.4: defines the keyword 'SHOULD' among the words that are used to define the significance of particular requirements; it places no requirement on anyone"

#rfc_requirement "RFC 2131" "§1.4 s8"
  "This word or the adjective \"RECOMMENDED\" means that there may exist valid reasons in particular circumstances to ignore this item, but the full implications should be understood and the case carefully weighed before choosing a different course." => not_applicable "RFC 2131 §1.4: defines the keyword 'SHOULD' ('This word or the adjective RECOMMENDED means ...') among the words that are used to define the significance of particular requirements; it places no requirement on anyone"

#rfc_requirement "RFC 2131" "§1.4 s9"
  "o \"SHOULD NOT\"" => not_applicable "RFC 2131 §1.4: defines the keyword 'SHOULD NOT' among the words that are used to define the significance of particular requirements; it places no requirement on anyone"

#rfc_requirement "RFC 2131" "§2 s18"
  "The 'client identifier' chosen by a DHCP client MUST be unique to that client within the subnet to which the client is attached." => stated Dhcp.ClientIdentifiersMust

#rfc_requirement "RFC 2131" "§2 s19"
  "If the client uses a 'client identifier' in one message, it MUST use that same identifier in all subsequent messages, to ensure that all servers correctly identify the client." => stated Dhcp.ClientSessionMust

#rfc_requirement "RFC 2131" "§2 s34"
  "The TCP/IP software SHOULD accept and forward to the IP layer any IP packets delivered to the client's hardware address before the IP address is configured; DHCP servers and BOOTP relay agents may not be able to deliver DHCP messages to clients that cannot accept hardware unicast datagrams before the TCP/IP software is configured." => stated Dhcp.UnconfiguredReceiveShould

#rfc_requirement "RFC 2131" "§2 s39"
  "They MUST be set to zero by clients and ignored by servers and relay agents." => stated Dhcp.ClientSendMust Dhcp.ServerImplOk

#rfc_requirement "RFC 2131" "§2 s42"
  "B: BROADCAST flag MBZ: MUST BE ZERO (reserved for future use)" => stated Dhcp.ClientSendMust

#rfc_requirement "RFC 2131" "§2.2 s13"
  "As a consistency check, the allocating server SHOULD probe the reused address before allocating the address, e.g., with an ICMP echo request, and the client SHOULD probe the newly received address, e.g., with ARP." => stated Dhcp.OfferProbeShould Dhcp.ClientCheckShould

#rfc_requirement "RFC 2131" "§3.1 s11"
  "When allocating a new address, servers SHOULD check that the offered network address is not already in use; e.g., the server may probe the offered address with an ICMP Echo Request." => stated Dhcp.OfferProbeShould

#rfc_requirement "RFC 2131" "§3.1 s12"
  "Servers SHOULD be implemented so that network administrators MAY choose to disable probes of newly allocated addresses." => stated Dhcp.OfferProbeShould

#rfc_requirement "RFC 2131" "§3.1 s27"
  "The client broadcasts a DHCPREQUEST message that MUST include the 'server identifier' option to indicate which server it has selected, and that MAY include other options specifying desired configuration values." => stated Dhcp.ClientSendMust

#rfc_requirement "RFC 2131" "§3.1 s28"
  "The 'requested IP address' option MUST be set to the value of 'yiaddr' in the DHCPOFFER message from the server." => stated Dhcp.ClientSendMust

#rfc_requirement "RFC 2131" "§3.1 s30"
  "To help ensure that any BOOTP relay agents forward the DHCPREQUEST message to the same set of DHCP servers that received the original DHCPDISCOVER message, the DHCPREQUEST message MUST use the same value in the DHCP message header's 'secs' field and be sent to the same IP broadcast address as the original DHCPDISCOVER message." => stated Dhcp.ClientSendMust Dhcp.ClientDestOk Dhcp.ClientStep.discover Dhcp.ClientStep.select

#rfc_requirement "RFC 2131" "§3.1 s37"
  "Any configuration parameters in the DHCPACK message SHOULD NOT conflict with those in the earlier DHCPOFFER message to which the client is responding." => stated Dhcp.ServerSendShould

#rfc_requirement "RFC 2131" "§3.1 s38"
  "The server SHOULD NOT check the offered network address at this point." => stated Dhcp.RequestProbeShould

#rfc_requirement "RFC 2131" "§3.1 s40"
  "If the selected server is unable to satisfy the DHCPREQUEST message (e.g., the requested network address has been allocated), the server SHOULD respond with a DHCPNAK message." => stated Dhcp.ServerStepShould

#rfc_requirement "RFC 2131" "§3.1 s42"
  "The server SHOULD mark an address offered to a client in a DHCPOFFER message as available if the server receives no DHCPREQUEST message from that client." => stated Dhcp.OfferReclaimShould

#rfc_requirement "RFC 2131" "§3.1 s45"
  "The client SHOULD perform a final check on the parameters (e.g., ARP for allocated network address), and notes the duration of the lease specified in the DHCPACK message." => stated Dhcp.ClientCheckShould

#rfc_requirement "RFC 2131" "§3.1 s47"
  "If the client detects that the address is already in use (e.g., through the use of ARP), the client MUST send a DHCPDECLINE message to the server and restarts the configuration process." => stated Dhcp.ClientStep.ackDecline Dhcp.ClientRestartMust

#rfc_requirement "RFC 2131" "§3.1 s48"
  "The client SHOULD wait a minimum of ten seconds before restarting the configuration process to avoid excessive network traffic in case of looping." => stated Dhcp.DeclineRestartShould

#rfc_requirement "RFC 2131" "§3.1 s54"
  "The client SHOULD notify the user that the initialization process has failed and is restarting." => stated Dhcp.RestartNoticeShould

#rfc_requirement "RFC 2131" "§3.1 s58"
  "If the client used a 'client identifier' when it obtained the lease, it MUST use the same 'client identifier' in the DHCPRELEASE message." => stated Dhcp.ClientSessionMust

#rfc_requirement "RFC 2131" "§3.2 s6"
  "As the client has not received its network address, it MUST NOT fill in the 'ciaddr' field." => stated Dhcp.ClientSendMust

#rfc_requirement "RFC 2131" "§3.2 s8"
  "If the client used a 'client identifier' to obtain its address, the client MUST use the same 'client identifier' in the DHCPREQUEST message." => stated Dhcp.ClientSessionMust

#rfc_requirement "RFC 2131" "§3.2 s11"
  "Servers SHOULD NOT check that the client's network address is already in use; the client may respond to ICMP Echo Request messages at this point." => stated Dhcp.RequestProbeShould

#rfc_requirement "RFC 2131" "§3.2 s12"
  "Server Client Server v v v | | | | Begins | | initialization | | | | | /|\\ | | _________ __/ | \\__________ | | /DHCPREQU EST | DHCPREQUEST\\ | |/ | \\| | | | Locates | Locates configuration | configuration | | | |\\ | /| | \\ | ___________/ | | \\ | / DHCPACK | | \\ _______ |/ | | DHCPACK\\ | | | Initialization | | complete | | \\| | | | | | (Subsequent | | DHCPACKS | | ignored) | | | | | | | v v v Figure 4: Timeline diagram of messages exchanged between DHCP client and servers when reusing a previously allocated network address If the client's request is invalid (e.g., the client has moved to a new subnet), servers SHOULD respond with a DHCPNAK message to the client." => stated Dhcp.ServerStepShould

#rfc_requirement "RFC 2131" "§3.2 s13"
  "Servers SHOULD NOT respond if their information is not guaranteed to be accurate." => stated Dhcp.ServerAccuracyShould

#rfc_requirement "RFC 2131" "§3.2 s14"
  "For example, a server that identifies a request for an expired binding that is owned by another server SHOULD NOT respond with a DHCPNAK unless the servers are using an explicit mechanism to maintain coherency among the servers." => stated Dhcp.ServerAccuracyShould

#rfc_requirement "RFC 2131" "§3.2 s16"
  "The server MUST broadcast the DHCPNAK message to the 0xffffffff broadcast address because the client may not have a correct network address or subnet mask, and the client may not be answering ARP requests." => stated Dhcp.ReplyDestOk

#rfc_requirement "RFC 2131" "§3.2 s17"
  "Otherwise, the server MUST send the DHCPNAK message to the IP address of the BOOTP relay agent, as recorded in 'giaddr'." => stated Dhcp.ReplyDestOk

#rfc_requirement "RFC 2131" "§3.2 s24"
  "If the client detects that the IP address in the DHCPACK message is already in use, the client MUST send a DHCPDECLINE message to the server and restarts the configuration process by requesting a new network address." => stated Dhcp.ClientStep.ackDecline Dhcp.ClientRestartMust

#rfc_requirement "RFC 2131" "§3.4 s3"
  "The servers SHOULD unicast the DHCPACK reply to the address given in the 'ciaddr' field of the DHCPINFORM message." => stated Dhcp.ReplyDestOk

#rfc_requirement "RFC 2131" "§3.4 s4"
  "The server SHOULD check the network address in a DHCPINFORM message for consistency, but MUST NOT check for an existing lease." => stated Dhcp.ServerStepShould Dhcp.ServerImplOk

#rfc_requirement "RFC 2131" "§3.5 s4"
  "If the client includes a list of parameters in a DHCPDISCOVER message, it MUST include that list in any subsequent DHCPREQUEST messages." => stated Dhcp.ClientSessionMust

#rfc_requirement "RFC 2131" "§3.5 s5"
  "The client SHOULD include the 'maximum DHCP message size' option to let the server know how large the server may make its DHCP messages." => stated Dhcp.ClientSendShould

#rfc_requirement "RFC 2131" "§3.5 s16"
  "If a server receives a DHCPREQUEST message with an invalid 'requested IP address', the server SHOULD respond to the client with a DHCPNAK message and may choose to report the problem to the system administrator." => stated Dhcp.ServerStepShould

#rfc_requirement "RFC 2131" "§3.7 s1"
  "A client SHOULD use DHCP to reacquire or verify its IP address and network parameters whenever the local network parameters may have changed; e.g., at system boot time or after a disconnection from the local network, as the local network configuration may change without the client's or user's knowledge." => stated Dhcp.ReacquireShould

#rfc_requirement "RFC 2131" "§4.1 s8"
  "A server with multiple network addresses MUST be prepared to to accept any of its network addresses as identifying that server in a DHCP message." => stated Dhcp.ServerStep

#rfc_requirement "RFC 2131" "§4.1 s9"
  "To accommodate potentially incomplete network connectivity, a server MUST choose an address as a 'server identifier' that, to the best of the server's knowledge, is reachable from the client." => stated Dhcp.ServerReplyOk

#rfc_requirement "RFC 2131" "§4.1 s10"
  "For example, if the DHCP server and the DHCP client are connected to the same subnet (i.e., the 'giaddr' field in the message from the client is zero), the server SHOULD select the IP address the server is using for communication on that subnet as the 'server identifier'." => stated Dhcp.ServerStepShould

#rfc_requirement "RFC 2131" "§4.1 s12"
  "If the server has received a message through a DHCP relay agent, the server SHOULD choose an address from the interface on which the message was recieved as the 'server identifier' (unless the server has other, better information on which to make its choice)." => stated Dhcp.ServerStepShould

-- partial: Dhcp.ClientDestOk with Dhcp.LeaseFrom states that the RENEWING DHCPREQUEST and the DHCPRELEASE are unicast to the lease's 'server identifier'; the unicast DHCPDISCOVER, INIT-REBOOT DHCPREQUEST and DHCPINFORM go to a `known` server address that no rule ties to a 'server identifier' option
#rfc_requirement "RFC 2131" "§4.1 s13"
  "DHCP clients MUST use the IP address provided in the 'server identifier' option for any unicast requests to the DHCP server." => missing

#rfc_requirement "RFC 2131" "§4.1 s20"
  "If the options in a DHCP message extend into the 'sname' and 'file' fields, the 'option overload' option MUST appear in the 'options' field, with value 1, 2 or 3, as specified in RFC 1533." => stated Dhcp.Conforms Dhcp.EncoderCorrect

#rfc_requirement "RFC 2131" "§4.1 s21"
  "If the 'option overload' option is present in the 'options' field, the options in the 'options' field MUST be terminated by an 'end' option, and MAY contain one or more 'pad' options to fill the options field." => stated Dhcp.Conforms Dhcp.EncoderCorrect

#rfc_requirement "RFC 2131" "§4.1 s22"
  "The options in the 'sname' and 'file' fields (if in use as indicated by the 'options overload' option) MUST begin with the first octet of the field, MUST be terminated by an 'end' option, and MUST be followed by 'pad' options to fill the remainder of the field." => stated Dhcp.Conforms Dhcp.EncoderCorrect

#rfc_requirement "RFC 2131" "§4.1 s23"
  "Any individual option in the 'options', 'sname' and 'file' fields MUST be entirely contained in that field." => stated Dhcp.Conforms Dhcp.EncoderCorrect

#rfc_requirement "RFC 2131" "§4.1 s24"
  "The options in the 'options' field MUST be interpreted first, so that any 'option overload' options may be interpreted." => stated Dhcp.DecoderCorrect

#rfc_requirement "RFC 2131" "§4.1 s25"
  "The 'file' field MUST be interpreted next (if the 'option overload' option indicates that the 'file' field contains DHCP options), followed by the 'sname' field." => stated Dhcp.DecoderCorrect

#rfc_requirement "RFC 2131" "§4.1 s30"
  "The client MUST adopt a retransmission strategy that incorporates a randomized exponential backoff algorithm to determine the delay between retransmissions." => stated Dhcp.BackoffMust Dhcp.ClientRetryDeadlineMust

#rfc_requirement "RFC 2131" "§4.1 s31"
  "The delay between retransmissions SHOULD be chosen to allow sufficient time for replies from the server to be delivered based on the characteristics of the internetwork between the client and the server." => missing

-- partial: Dhcp.BackoffShould states a first retransmission delay of 4 s within plus or minus 1 s (Dhcp.BackoffMust requires some randomization); that the offset is a uniform random number from -1 to +1 is not stated
#rfc_requirement "RFC 2131" "§4.1 s32"
  "For example, in a 10Mb/sec Ethernet internetwork, the delay before the first retransmission SHOULD be 4 seconds randomized by the value of a uniform random number chosen from the range -1 to +1." => missing

-- partial: Dhcp.BackoffShould states a second retransmission delay of 8 s within plus or minus 1 s (Dhcp.BackoffMust requires some randomization); that the offset is a uniform random number from -1 to +1 is not stated
#rfc_requirement "RFC 2131" "§4.1 s34"
  "The delay before the next retransmission SHOULD be 8 seconds randomized by the value of a uniform number chosen from the range -1 to +1." => missing

#rfc_requirement "RFC 2131" "§4.1 s35"
  "The retransmission delay SHOULD be doubled with subsequent retransmissions up to a maximum of 64 seconds." => stated Dhcp.BackoffShould

#rfc_requirement "RFC 2131" "§4.1 s38"
  "A DHCP client MUST choose 'xid's in such a way as to minimize the chance of using an 'xid' identical to one used by another client." => stated Dhcp.XidMapMust Dhcp.XidMust

#rfc_requirement "RFC 2131" "§4.1 s45"
  "A client that cannot receive unicast IP datagrams until its protocol software has been configured with an IP address SHOULD set the BROADCAST bit in the 'flags' field to 1 in any DHCPDISCOVER or DHCPREQUEST messages that client sends." => stated Dhcp.ClientSendShould

#rfc_requirement "RFC 2131" "§4.1 s47"
  "A client that can receive unicast IP datagrams before its protocol software has been configured SHOULD clear the BROADCAST bit to 0." => stated Dhcp.ClientSendShould

#rfc_requirement "RFC 2131" "§4.1 s49"
  "A server or relay agent sending or relaying a DHCP message directly to a DHCP client (i.e., not to a relay agent specified in the 'giaddr' field) SHOULD examine the BROADCAST bit in the 'flags' field." => stated Dhcp.ReplyDestOk

#rfc_requirement "RFC 2131" "§4.1 s50"
  "If this bit is set to 1, the DHCP message SHOULD be sent as an IP broadcast using an IP broadcast address (preferably 0xffffffff) as the IP destination address and the link-layer broadcast address as the link-layer destination address." => stated Dhcp.ReplyDestOk

#rfc_requirement "RFC 2131" "§4.1 s51"
  "If the BROADCAST bit is cleared to 0, the message SHOULD be sent as an IP unicast to the IP address specified in the 'yiaddr' field and the link-layer address specified in the 'chaddr' field." => stated Dhcp.ReplyDestOk

#rfc_requirement "RFC 2131" "§4.2 s8"
  "If the client supplies a 'client identifier', the client MUST use the same 'client identifier' in all subsequent messages, and the server MUST use that identifier to identify the client." => stated Dhcp.ClientSessionMust Dhcp.ServerStep

#rfc_requirement "RFC 2131" "§4.2 s9"
  "If the client does not provide a 'client identifier' option, the server MUST use the contents of the 'chaddr' field to identify the client." => stated Dhcp.ServerStep

#rfc_requirement "RFC 2131" "§4.2 s15"
  "The client implementation of DHCP SHOULD provide a mechanism for the user to select directly the 'vendor class identifier' values." => stated Dhcp.VendorClassShould

#rfc_requirement "RFC 2131" "§4.3.1 s3"
  "If an address is available, the new address SHOULD be chosen as follows:" => stated Dhcp.OfferAddrShould Dhcp.ServerStepShould

#rfc_requirement "RFC 2131" "§4.3.1 s9"
  "While not required for correct operation of DHCP, the server SHOULD NOT reuse the selected network address before the client responds to the server's DHCPOFFER message." => stated Dhcp.ServerStepShould

-- partial: Dhcp.ServerSendMust states every MUST and MUST NOT cell of Table 3 except the 'Client identifier' MUST NOT in DHCPOFFER and DHCPACK, which the spec replaces with the RFC 6842 §3 row (MUST when the client sent one, MUST NOT otherwise)
#rfc_requirement "RFC 2131" "§4.3.1 s13"
  "Field DHCPOFFER DHCPACK DHCPNAK ----- --------- ------- ------- 'op' BOOTREPLY BOOTREPLY BOOTREPLY 'htype' (From \"Assigned Numbers\" RFC) 'hlen' (Hardware address length in octets) 'hops' 0 0 0 'xid' 'xid' from client 'xid' from client 'xid' from client DHCPDISCOVER DHCPREQUEST DHCPREQUEST message message message 'secs' 0 0 0 'ciaddr' 0 'ciaddr' from 0 DHCPREQUEST or 0 'yiaddr' IP address offered IP address 0 to client assigned to client 'siaddr' IP address of next IP address of next 0 bootstrap server bootstrap server 'flags' 'flags' from 'flags' from 'flags' from client DHCPDISCOVER client DHCPREQUEST client DHCPREQUEST message message message 'giaddr' 'giaddr' from 'giaddr' from 'giaddr' from client DHCPDISCOVER client DHCPREQUEST client DHCPREQUEST message message message 'chaddr' 'chaddr' from 'chaddr' from 'chaddr' from client DHCPDISCOVER client DHCPREQUEST client DHCPREQUEST message message message 'sname' Server host name Server host name (unused) or options or options 'file' Client boot file Client boot file (unused) name or options name or options 'options' options options Option DHCPOFFER DHCPACK DHCPNAK ------ --------- ------- ------- Requested IP address MUST NOT MUST NOT MUST NOT IP address lease time MUST MUST (DHCPREQUEST) MUST NOT MUST NOT (DHCPINFORM) Use 'file'/'sname' fields MAY MAY MUST NOT DHCP message type DHCPOFFER DHCPACK DHCPNAK Parameter request list MUST NOT MUST NOT MUST NOT Message SHOULD SHOULD SHOULD Client identifier MUST NOT MUST NOT MAY Vendor class identifier MAY MAY MAY Server identifier MUST MUST MUST Maximum message size MUST NOT MUST NOT MUST NOT All others MAY MAY MUST NOT Table 3: Fields and options used by DHCP servers Once the network address and lease have been determined, the server constructs a DHCPOFFER message with the offered configuration parameters." => missing

#rfc_requirement "RFC 2131" "§4.3.1 s15"
  "The configuration parameters MUST be selected by applying the following rules in the order given below." => stated Dhcp.ServerConfig.SelectOk Dhcp.ServerParamsMust

#rfc_requirement "RFC 2131" "§4.3.1 s17"
  "The server MUST return to the client:" => stated Dhcp.ServerStep Dhcp.OfferLeaseMust Dhcp.ServerConfig.SelectOk Dhcp.ServerParamsMust

#rfc_requirement "RFC 2131" "§4.3.1 s19"
  "-- IF the server has been explicitly configured with a default value for the parameter, the server MUST include that value in an appropriate option in the 'option' field, ELSE -- IF the server recognizes the parameter as a parameter defined in the Host Requirements Document, the server MUST include the default value for that parameter as given in the Host Requirements Document in an appropriate option in the 'option' field, ELSE -- The server MUST NOT return a value for that parameter, The server MUST supply as many of the requested parameters as possible and MUST omit any parameters it cannot provide." => stated Dhcp.ServerConfig.SelectOk Dhcp.ServerParamsMust

#rfc_requirement "RFC 2131" "§4.3.1 s20"
  "The server MUST include each requested parameter only once unless explicitly allowed in the DHCP Options and BOOTP Vendor Extensions document." => stated Dhcp.ServerParamsMust Dhcp.Conforms

#rfc_requirement "RFC 2131" "§4.3.1 s21"
  "o Any parameters from the existing binding that differ from the Host Requirements Document defaults, o Any parameters specific to this client (as identified by the contents of 'chaddr' or 'client identifier' in the DHCPDISCOVER or DHCPREQUEST message), e.g., as configured by the network administrator, o Any parameters specific to this client's class (as identified by the contents of the 'vendor class identifier' option in the DHCPDISCOVER or DHCPREQUEST message), e.g., as configured by the network administrator; the parameters MUST be identified by an exact match between the client's vendor class identifiers and the client's classes identified in the server, o Parameters with non-default values on the client's subnet." => stated Dhcp.ServerConfig.SelectOk Dhcp.ServerParamsMust

#rfc_requirement "RFC 2131" "§4.3.2 s4"
  "If the client uses a 'client identifier' in a DHCPREQUEST message, it MUST use that same 'client identifier' in all subsequent messages." => stated Dhcp.ClientSessionMust

#rfc_requirement "RFC 2131" "§4.3.2 s5"
  "If the client included a list of requested parameters in a DHCPDISCOVER message, it MUST include that list in all subsequent messages." => stated Dhcp.ClientSessionMust

#rfc_requirement "RFC 2131" "§4.3.2 s6"
  "Any configuration parameters in the DHCPACK message SHOULD NOT conflict with those in the earlier DHCPOFFER message to which the client is responding." => stated Dhcp.ServerSendShould

#rfc_requirement "RFC 2131" "§4.3.2 s7"
  "The client SHOULD use the parameters in the DHCPACK message for configuration." => stated Dhcp.AckParametersShould

#rfc_requirement "RFC 2131" "§4.3.2 s10"
  "Client inserts the address of the selected server in 'server identifier', 'ciaddr' MUST be zero, 'requested IP address' MUST be filled in with the yiaddr value from the chosen DHCPOFFER." => stated Dhcp.ClientSendMust

#rfc_requirement "RFC 2131" "§4.3.2 s16"
  "As an implementation detail, servers SHOULD NOT reuse offered addresses and may use an implementation-specific timeout mechanism to decide when to reuse an offered address." => stated Dhcp.ServerStepShould

#rfc_requirement "RFC 2131" "§4.3.2 s18"
  "'server identifier' MUST NOT be filled in, 'requested IP address' option MUST be filled in with client's notion of its previously assigned address." => stated Dhcp.ClientSendMust Dhcp.ClientStep.reboot

#rfc_requirement "RFC 2131" "§4.3.2 s19"
  "'ciaddr' MUST be zero." => stated Dhcp.ClientSendMust

#rfc_requirement "RFC 2131" "§4.3.2 s21"
  "Server SHOULD send a DHCPNAK message to the client if the 'requested IP address' is incorrect, or is on the wrong network." => stated Dhcp.ServerStepShould

#rfc_requirement "RFC 2131" "§4.3.2 s23"
  "If the DHCP server detects that the client is on the wrong net (i.e., the result of applying the local subnet mask or remote subnet mask (if 'giaddr' is not zero) to 'requested IP address' option value doesn't match reality), then the server SHOULD send a DHCPNAK message to the client." => stated Dhcp.ServerStepShould

#rfc_requirement "RFC 2131" "§4.3.2 s25"
  "If not, then the server SHOULD send a DHCPNAK message to the client." => stated Dhcp.ServerStepShould

-- partial: Dhcp.ServerStep states that the server remains silent to an INIT-REBOOT client it has no record of on the correct network; the MAY warning to the network administrator is not defined
#rfc_requirement "RFC 2131" "§4.3.2 s26"
  "If the DHCP server has no record of this client, then it MUST remain silent, and MAY output a warning to the network administrator." => missing

#rfc_requirement "RFC 2131" "§4.3.2 s29"
  "The server MUST broadcast the DHCPNAK message to the 0xffffffff broadcast address because the client may not have a correct network address or subnet mask, and the client may not be answering ARP requests." => stated Dhcp.ReplyDestOk

#rfc_requirement "RFC 2131" "§4.3.2 s31"
  "The server MUST set the broadcast bit in the DHCPNAK, so that the relay agent will broadcast the DHCPNAK to the client, because the client may not have a correct network address or subnet mask, and the client may not be answering ARP requests." => stated Dhcp.ServerSendMust

#rfc_requirement "RFC 2131" "§4.3.2 s33"
  "'server identifier' MUST NOT be filled in, 'requested IP address' option MUST NOT be filled in, 'ciaddr' MUST be filled in with client's IP address." => stated Dhcp.ClientSendMust Dhcp.ClientStep.renew

#rfc_requirement "RFC 2131" "§4.3.2 s40"
  "'server identifier' MUST NOT be filled in, 'requested IP address' option MUST NOT be filled in, 'ciaddr' MUST be filled in with client's IP address." => stated Dhcp.ClientSendMust Dhcp.ClientStep.rebind

#rfc_requirement "RFC 2131" "§4.3.2 s42"
  "This message MUST be broadcast to the 0xffffffff IP broadcast address." => stated Dhcp.ClientDestOk

#rfc_requirement "RFC 2131" "§4.3.2 s43"
  "The DHCP server SHOULD check 'ciaddr' for correctness before replying to the DHCPREQUEST." => stated Dhcp.ServerStepShould

#rfc_requirement "RFC 2131" "§4.3.3 s2"
  "The server MUST mark the network address as not available and SHOULD notify the local system administrator of a possible configuration problem." => stated Dhcp.ServerStep Dhcp.DeclineNoticeShould

#rfc_requirement "RFC 2131" "§4.3.4 s2"
  "The server SHOULD retain a record of the client's initialization parameters for possible reuse in response to subsequent requests from the client." => stated Dhcp.ServerStepShould

#rfc_requirement "RFC 2131" "§4.3.5 s2"
  "The server MUST NOT send a lease expiration time to the client and SHOULD NOT fill in 'yiaddr'." => stated Dhcp.ServerSendMust Dhcp.ServerSendShould

-- partial: Dhcp.StartDelayShould states a wait of one to ten seconds before the first DHCPDISCOVER; that the wait is random is not stated
#rfc_requirement "RFC 2131" "§4.4.1 s2"
  "The client SHOULD wait a random time between one and ten seconds to desynchronize the use of DHCP at startup." => missing

#rfc_requirement "RFC 2131" "§4.4.1 s6"
  "The client MUST include its hardware address in the 'chaddr' field, if necessary for delivery of DHCP reply messages." => stated Dhcp.ClientSendMust

#rfc_requirement "RFC 2131" "§4.4.1 s8"
  "If the client included a list of requested parameters in a DHCPDISCOVER message, it MUST include that list in all subsequent messages." => stated Dhcp.ClientSessionMust

#rfc_requirement "RFC 2131" "§4.4.1 s17"
  "Option DHCPDISCOVER DHCPREQUEST DHCPDECLINE, DHCPINFORM DHCPRELEASE ------ ------------ ----------- ----------- Requested IP address MAY MUST (in MUST (DISCOVER) SELECTING or (DHCPDECLINE), MUST NOT INIT-REBOOT) MUST NOT (INFORM) MUST NOT (in (DHCPRELEASE) BOUND or RENEWING) IP address lease time MAY MAY MUST NOT (DISCOVER) MUST NOT (INFORM) Use 'file'/'sname' fields MAY MAY MAY DHCP message type DHCPDISCOVER/ DHCPREQUEST DHCPDECLINE/ DHCPINFORM DHCPRELEASE Client identifier MAY MAY MAY Vendor class identifier MAY MAY MUST NOT Server identifier MUST NOT MUST (after MUST SELECTING) MUST NOT (after INIT-REBOOT, BOUND, RENEWING or REBINDING) Parameter request list MAY MAY MUST NOT Maximum message size MAY MAY MUST NOT Message SHOULD NOT SHOULD NOT SHOULD Site-specific MAY MAY MUST NOT All others MAY MAY MUST NOT Table 5: Fields and options used by DHCP clients If the parameters are acceptable, the client records the address of the server that supplied the parameters from the 'server identifier' field and sends that address in the 'server identifier' field of a DHCPREQUEST broadcast message." => stated Dhcp.ClientSendMust

#rfc_requirement "RFC 2131" "§4.4.1 s21"
  "The client SHOULD perform a check on the suggested address to ensure that the address is not already in use." => stated Dhcp.ClientCheckShould

#rfc_requirement "RFC 2131" "§4.4.1 s24"
  "If the network address appears to be in use, the client MUST send a DHCPDECLINE message to the server." => stated Dhcp.ClientStep.ackDecline

#rfc_requirement "RFC 2131" "§4.4.1 s25"
  "The client SHOULD broadcast an ARP reply to announce the client's new IP address and clear any outdated ARP cache entries in hosts on the client's subnet." => stated Dhcp.ClientAnnounceShould

#rfc_requirement "RFC 2131" "§4.4.2 s2"
  "The client MUST insert its known network address as a 'requested IP address' option in the DHCPREQUEST message." => stated Dhcp.ClientSendMust Dhcp.ClientStep.reboot

#rfc_requirement "RFC 2131" "§4.4.2 s6"
  "The client MUST NOT include a 'server identifier' in the DHCPREQUEST message." => stated Dhcp.ClientSendMust

#rfc_requirement "RFC 2131" "§4.4.3 s5"
  "The client SHOULD NOT request lease time parameters." => stated Dhcp.ClientSendShould

#rfc_requirement "RFC 2131" "§4.4.3 s7"
  "DHCPINFORM messages MUST be directed to the 'DHCP server' UDP port." => stated Dhcp.ClientDestOk

-- partial: Dhcp.ClientStep.informGiveUp lets the client end the DHCPINFORM wait and Dhcp.InformGiveUpDue names the 60 seconds or 4 tries, but no rule requires the give-up once due; the message informing the user and the Appendix A defaults are not stated
#rfc_requirement "RFC 2131" "§4.4.3 s9"
  "If the client does not receive a DHCPACK within a reasonable period of time (60 seconds or 4 tries if using timeout suggested in section 4.1), then it SHOULD display a message informing the user of the problem, and then SHOULD begin network processing using suitable defaults as per Appendix A." => missing

#rfc_requirement "RFC 2131" "§4.4.5 s4"
  "T1 MUST be earlier than T2, which, in turn, MUST be earlier than the time at which the client's lease will expire." => stated Dhcp.LeaseTimesOk Dhcp.ServerTimesMust

#rfc_requirement "RFC 2131" "§4.4.5 s9"
  "The client MUST NOT include a 'server identifier' in the DHCPREQUEST message." => stated Dhcp.ClientSendMust

#rfc_requirement "RFC 2131" "§4.4.5 s15"
  "The client MUST NOT include a 'server identifier' in the DHCPREQUEST message." => stated Dhcp.ClientSendMust

-- partial: Dhcp.LeaseTimesShould states T1 and T2 within a fuzz of their fixed values; that the fuzz is random is not stated
#rfc_requirement "RFC 2131" "§4.4.5 s19"
  "Times T1 and T2 SHOULD be chosen with some random \"fuzz\" around a fixed value, to avoid synchronization of client reacquisition." => missing

#rfc_requirement "RFC 2131" "§4.4.5 s22"
  "The server SHOULD return T1 and T2, and their values SHOULD be adjusted from their original values to take account of the time remaining on the lease." => stated Dhcp.ServerSendShould Dhcp.ServerStepShould

#rfc_requirement "RFC 2131" "§4.4.5 s23"
  "In both RENEWING and REBINDING states, if the client receives no response to its DHCPREQUEST message, the client SHOULD wait one-half of the remaining time until T2 (in RENEWING state) and one-half of the remaining lease time (in REBINDING state), down to a minimum of 60 seconds, before retransmitting the DHCPREQUEST message." => stated Dhcp.RenewWaitShould

#rfc_requirement "RFC 2131" "§4.4.5 s24"
  "If the lease expires before the client receives a DHCPACK, the client moves to INIT state, MUST immediately stop any other network processing and requests network initialization parameters as if the client were uninitialized." => stated Dhcp.ClientExpiryMust Dhcp.ClientStep.expire Dhcp.ClientRestartMust

#rfc_requirement "RFC 2131" "§4.4.5 s25"
  "If the client then receives a DHCPACK allocating that client its previous network address, the client SHOULD continue network processing." => stated Dhcp.ClientStep.ackBound

-- partial: Dhcp.ClientStep.expire with Dhcp.ClientExpiryMust states that the client stops using the previous address; notifying the local users of the problem is not stated
#rfc_requirement "RFC 2131" "§4.4.5 s26"
  "If the client is given a new network address, it MUST NOT continue using the previous network address and SHOULD notify the local users of the problem." => missing

#rfc_requirements "RFC 2131"
