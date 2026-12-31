import DnsSockets.ConnectionsAnswered
import DnsSockets.DatagramsAnswered
import DnsSockets.WrongConnections
import DnsSockets.WrongDatagrams
import RestsOnFoundations

/-! The release theorems about a program that serves DNS on the sockets of a network, as the documentation shows it: over UDP and over TCP it
answers what it reads. Then the wrong programs that the statements refuse, with a right one that passes. Each rests on Lean's foundations alone
(`RestsOnFoundations`).

Both ask that the memory that the program gives the DNS server is lawful (`MemoryLawful`). -/

#rests_on_foundations
  DnsSockets.datagrams_answered
  DnsSockets.connections_answered

#rests_on_foundations
  DnsSockets.WrongDatagrams.other_client_refuted
  DnsSockets.WrongDatagrams.other_socket_refuted
  DnsSockets.WrongDatagrams.lost_refuted
  DnsSockets.WrongDatagrams.lost_before_no_query_refuted
  DnsSockets.WrongDatagrams.lost_before_other_call_refuted
  DnsSockets.WrongDatagrams.twice_refuted
  DnsSockets.WrongDatagrams.unasked_refuted
  DnsSockets.WrongDatagrams.cut_refuted
  DnsSockets.WrongConnections.right_passes
  DnsSockets.WrongConnections.lost_refuted
  DnsSockets.WrongConnections.cut_refuted
  DnsSockets.WrongConnections.swapped_refuted
  DnsSockets.WrongConnections.twice_refuted
  DnsSockets.WrongConnections.other_refuted
