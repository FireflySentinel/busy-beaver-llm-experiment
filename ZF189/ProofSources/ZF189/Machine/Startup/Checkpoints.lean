module
public import ZF189.Machine.Startup.Replay

@[expose] public section

namespace M189.Startup

/-- Boundary configurations of the blank run, encoded with the bit closest to
the head in the least significant position of each tape word. -/
def checkpoint1 : Packed := (31, 0x157aacfffffffff4, 0x7e45f951)
def checkpoint2 : Packed := (108, 0x555573ffffffffffffffff, 0x3f22fc)

end M189.Startup
