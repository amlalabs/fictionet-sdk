import Quic.Witnesses.Fixtures

section

namespace QuicSpec.VersionInfoSatisfiable
open QuicSpec QuicSpec.PacketWire
#print axioms exchange_satisfiable
#print axioms silent_client_fails
#print axioms downgrade_detected
#print axioms compatible_satisfiable
#print axioms unconverted_must_abort
#print axioms incompatible_satisfiable
#print axioms abort_with_listed_fails

end QuicSpec.VersionInfoSatisfiable

end
