module
public import ZF187.Machine.Startup.Replay

@[expose] public section

namespace M187.Startup

/-- Boundary configurations of the blank run, encoded with the bit closest to
the head in the least significant position of each tape word. -/
def checkpoint1 : Packed := (31, 0xabd567ffffffff, 0xfc8bf2a25)
def checkpoint2 : Packed := (106, 0x555573ffffffffffffffff, 0x3f22fc)

end M187.Startup
